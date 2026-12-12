/-
Copyright (c) 2025 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module

prelude
import Lake.Build.Infos
public import Lake.Build.Job.Monad
import Lake.Config.Monad
import all Lake.Build.Key

open Lean

namespace Lake

/-- Target input for a facet fetch: statically known workspace data or a dynamic job. -/
inductive FacetTarget (key : BuildKey) where
| static (kind : Name) (data : DataType.{0} kind) (h_eq : BuildData key = DataType.{0} kind)
| job (job : Job (BuildData key))

@[inline] def fetchStaticFacet
  [ToString ρ] (root : ρ) (target : BuildKey) (kind : Name) (data : DataType.{0} kind) (facet : Name)
: FetchM (Job (BuildData (.facet target facet))) := do
  let some cfg := (← getWorkspace).findFacetConfig? facet
    | error s!"invalid target '{root}': unknown facet '{facet}'"
  let job : Job (FacetOut facet) ← fetch (.facet target kind data facet)
  return {job with kind := cfg.outKind}

variable (defaultPkg : Package) (root : PartialBuildKey) in
def PartialBuildKey.fetchTarget
  (self : PartialBuildKey)
: FetchM ((key : BuildKey) × FacetTarget key) := do
  match self with
  | .module modName =>
    let some mod ← findModule? modName
      | error s!"invalid target '{root}': module '{modName}' not found in workspace"
    return ⟨.packageModule mod.pkg.keyName modName, .static Module.facetKind (cast (by simp) mod) rfl⟩
  | .package pkgName =>
    let pkg ← resolveTargetPackageD pkgName
    return ⟨.package pkg.keyName, .static Package.facetKind (cast (by simp) pkg) rfl⟩
  | .packageModule pkgName modName =>
    let pkg ← resolveTargetPackageD pkgName
    let some mod := pkg.findTargetModule? modName
      | error s!"invalid target '{root}': module target '{modName}' not found in package '{pkg.prettyName}'"
    return ⟨.packageModule pkg.keyName modName, .static Module.facetKind (cast (by simp) mod) rfl⟩
  | .packageTarget pkgName target =>
    let pkg ← resolveTargetPackageD pkgName
    let key := BuildKey.packageTarget pkg.keyName target
    if let some decl := pkg.findTargetDecl? target then
      if h : decl.kind.isAnonymous then
        let job ← (pkg.target target).fetch
        return ⟨key, .job (cast (by simp) job)⟩
      else
        let tgt := decl.mkConfigTarget pkg
        let tgt := cast (by simp [decl.target_eq_type h]) tgt
        return ⟨key, .static decl.kind tgt (by simp [decl.data_eq_target h, decl.target_eq_type h])⟩
    else
      error s!"invalid target '{root}': target not found in package '{pkg.prettyName}'"
  | .facet target shortFacet =>
    -- Use the resolved target for the facet's build-store key.
    match ← PartialBuildKey.fetchTarget target with
    | ⟨target, .static kind data _⟩ =>
      let shortFacet := if shortFacet.isAnonymous then `default else shortFacet
      have facet := kind ++ shortFacet
      let job ← fetchStaticFacet root target kind data facet
      return ⟨.facet target facet, .job job⟩
    | ⟨target, .job job⟩ =>
      let kind := job.kind
      if h : kind.isAnonymous then
        error s!"invalid target '{root}': targets of opaque data kinds do not support facets"
      else
        let shortFacet := if shortFacet.isAnonymous then `default else shortFacet
        have facet := kind ++ shortFacet
        let some cfg := (← getWorkspace).findFacetConfig? facet
          | error s!"invalid target '{root}': unknown facet '{facet}'"
        let job ← (job.cast h).bindM (kind := cfg.outKind) fun data =>
          fetch (.facet target kind data facet)
        return ⟨.facet target facet, .job (cast (by simp) job)⟩
where
  @[inline] resolveTargetPackageD  (name : Name) : FetchM Package := do
    match name with
    | .anonymous =>
      return defaultPkg
    | p@(.num ..) =>
      let some pkg ← findPackageByKey? p
        | error s!"invalid target '{root}': package '{name}' not found in workspace"
      return pkg
    | p =>
      let some pkg ← findPackageByName? p
        | error s!"invalid target '{root}': package '{name}' not found in workspace"
      return pkg

/-- **For internal use only.** -/
@[inline] public def PartialBuildKey.fetchInCore
  (defaultPkg : Package) (self : PartialBuildKey)
: FetchM ((key : BuildKey) × Job (BuildData key)) := do
  match ← PartialBuildKey.fetchTarget defaultPkg self self with
  | ⟨key, .static kind data h_eq⟩ =>
    match self with
    | .packageTarget .. =>
      let facet := kind.str "default"
      let info := BuildInfo.facet key kind data facet
      return ⟨key.facet facet, ← info.fetch⟩
    | _ =>
      return ⟨key, cast (by rw [h_eq]) <| Job.pure (kind := ⟨kind, fun _ => rfl⟩) data⟩
  | ⟨key, .job job⟩ =>
    return ⟨key, job⟩

/--
Fetches the target specified by this key, resolving gaps as needed.

* A missing package (i.e., `Name.anonymous`) is filled in with `defaultPkg`.
* Facets are qualified by the their input target's kind, and missing facets
  are replaced by their kind's `default`.
* Package targets ending in `moduleTargetIndicator` are converted to module package targets.
* Package targets for non-dynamic targets (i.e., non-`target`) produce their default facet
  rather than their configuration.
-/
@[inline] public def PartialBuildKey.fetchIn (defaultPkg : Package) (self : PartialBuildKey) : FetchM OpaqueJob :=
  (·.2.toOpaque) <$> fetchInCore defaultPkg self

variable (root : BuildKey) in
def BuildKey.fetchTarget
  (self : BuildKey)
: FetchM (FacetTarget self) :=
  match self with
  | .module modName => do
    let some mod ← findModule? modName
      | error s!"invalid target '{root}': module '{modName}' not found in workspace"
    return .static Module.facetKind (cast (by simp) mod) rfl
  | .package pkgName => do
    let some pkg ← findPackageByKey? pkgName
      | error s!"invalid target '{root}': package '{pkgName}' not found in workspace"
    return .static Package.facetKind (cast (by simp) pkg.toPackage) rfl
  | .packageModule pkgName modName => do
    let some pkg ← findPackageByKey? pkgName
      | error s!"invalid target '{root}': package '{pkgName}' not found in workspace"
    let some mod := pkg.findTargetModule? modName
      | error s!"invalid target '{root}': module '{modName}' not found in package '{pkg.prettyName}'"
    return .static Module.facetKind (cast (by simp) mod) rfl
  | .packageTarget pkgName target => do
    let some pkg ← findPackageByKey? pkgName
      | error s!"invalid target '{root}': package '{pkgName}' not found in workspace"
    if let some decl := pkg.findTargetDecl? target then
      if h : decl.kind.isAnonymous then
        return .job (← fetch <| pkg.target target)
      else
        let tgt := decl.mkConfigTarget pkg.toPackage
        let tgt := cast (by simp [decl.target_eq_type h]) tgt
        have h_eq : BuildData (.packageTarget pkgName target) = DataType.{0} decl.kind :=
          (congrArg (CustomData · target) pkg.keyName_eq.symm).trans
            ((decl.data_eq_target h).trans (decl.target_eq_type h).symm)
        return .static decl.kind tgt h_eq
    else
      return .job (← fetch <| pkg.target target)
  | .facet target facetName => do
    match ← BuildKey.fetchTarget target with
    | .static kind data _ =>
      return .job (← fetchStaticFacet root target kind data facetName)
    | .job job =>
      let kind := job.kind
      if h : kind.isAnonymous then
        error s!"invalid target '{self}': targets of opaque data kinds do not support facets"
      else
        let some cfg := (← getWorkspace).findFacetConfig? facetName
          | error s!"invalid target '{root}': unknown facet '{facetName}'"
        return .job <| ← (job.cast h).bindM (kind := cfg.outKind) fun data =>
          fetch (.facet target kind data facetName)

def BuildKey.fetchCore
  (root : BuildKey) (self : BuildKey)
: FetchM (Job (BuildData self)) := do
  match ← BuildKey.fetchTarget root self with
  | .static kind data h_eq =>
    return cast (by rw [h_eq]) <| Job.pure (kind := ⟨kind, fun _ => rfl⟩) data
  | .job job =>
    return job

@[inline] public protected def BuildKey.fetch
  (self : BuildKey) [FamilyOut BuildData self α] : FetchM (Job α)
:= cast (by simp) <| fetchCore self self

public protected def Target.fetchIn
  [DataKind α] (defaultPkg : Package) (self : Target α) : FetchM (Job α)
:= do
  let ⟨_, job⟩ ← self.key.fetchInCore defaultPkg
  have ⟨kind, ⟨h_anon, h_kind⟩⟩ := (inferInstance : DataKind α)
  if h : job.kind.name = kind then
    have h := by
      have h_job := h ▸ job.kind.wf
      rw [h_job h_anon, h_kind]
    return cast h job
  else
    let actual := if job.kind.name.isAnonymous then "unknown" else s!"'{job.kind.name}'"
    error s!"type mismatch in target '{self.key}': expected '{kind}', got {actual}"

public protected def TargetArray.fetchIn
  [DataKind α] (defaultPkg : Package) (self : TargetArray α) (traceCaption := "<targets>")
: FetchM (Job (Array α)) :=
  Job.collectArray (traceCaption := traceCaption) <$> self.mapM (·.fetchIn defaultPkg)
