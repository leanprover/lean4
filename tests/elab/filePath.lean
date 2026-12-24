/-! Test file path operations on both platform-specific and UTF-8 paths. -/

open System
open System.Platform

def norm (f : FilePath) : String :=
  f.toString.map fun c => if c == '\\' then '/' else c

#eval FilePath.isAbsolute (if isWindows then "C:\\foo" else "/foo")
#eval FilePath.isAbsolute "a/b"

#eval norm <| ("a" : FilePath) / "b"
#eval norm <| ("a" : FilePath) / "b" / "c"
#eval norm <| ("a" : FilePath) / "/b/c"

#eval norm <$> FilePath.parent "a/b"
#eval norm <$> FilePath.parent "a/b/c"
#eval norm <$> FilePath.parent "a"

/-! Test FilePath.parent with absolute paths general cases -/
#eval norm <$> FilePath.parent "/a/b/c"
#eval norm <$> FilePath.parent "/a"
#eval norm <$> FilePath.parent "/aaa"
#eval norm <$> FilePath.parent "/"

/-!
  Test FilePath.parent with absolute paths for OS specific cases
  Some of these tests are not meaningful on Unix but are included for clarity
 -/
def testParentAcrossOS (p : FilePath) (windowsParent : Option String) (unixParent : Option String) : Bool :=
  if isWindows then
    p.parent == windowsParent
  else
    p.parent == unixParent


#eval testParentAcrossOS "c:/a/b" "c:/a" "c:/a"
#eval testParentAcrossOS "c:/a" "c:/" "c:"
#eval testParentAcrossOS "c:/" none "c:"
#eval testParentAcrossOS "c:" none none

#eval FilePath.fileName "a/b"

#eval FilePath.fileStem "a/b"
#eval FilePath.fileStem "a/b.tar.gz"
#eval FilePath.fileStem "a/.gitignore"

#eval norm <| FilePath.withFileName "a/b" "c"

#eval FilePath.extension "a/b"
#eval FilePath.extension "a/b.txt"
#eval FilePath.extension "a/.gitignore"

#eval norm <| FilePath.withExtension "a/b.tar.gz" "xz"
#eval norm <| FilePath.withExtension "a/b.tar.gz" ""
#eval norm <| FilePath.withExtension "a/b" "tar.gz"

#eval norm <| FilePath.addExtension "a/b.tar.gz" "bak"

#guard FilePath.fileName "" == none
#guard FilePath.fileName "🚀" == some "🚀"
#guard FilePath.fileName "目录/α🚀.txt" == some "α🚀.txt"
#guard FilePath.fileName "目录/α🚀/" == none
#guard FilePath.fileName "目录/.." == none
#guard FilePath.fileName "α/β\\γ" == some (if isWindows then "γ" else "β\\γ")
#guard testParentAcrossOS "α/β\\γ" "α/β" "α"
#guard testParentAcrossOS "/α/β🚀" "/α" "/α"
#guard testParentAcrossOS "/🚀" "/" "/"
#guard FilePath.parent "🚀" == none
#guard FilePath.fileStem "目录/α.β.γ" == some "α.β"
#guard FilePath.extension "目录/α.β.γ" == some "γ"
#guard FilePath.fileStem "α/.目录" == some ".目录"
#guard FilePath.extension "α/.目录" == none
#guard FilePath.extension "🚀." == some ""
#guard FilePath.extension "α.β/γ" == none

private def checkExtensions (p : FilePath) (ext : String) : Bool :=
  let setName := fun (name : Option String) =>
    match name with
    | some f => p.withFileName (if ext.isEmpty then f else f ++ "." ++ ext)
    | none => p
  p.addExtension ext == setName p.fileName && p.withExtension ext == setName p.fileStem

#guard ["", ".", "..", "a/.", "/", "/x", "a/", "a.b/c", "a//c.d", "C:\\α", "a/b:c", "🚀"].all fun p =>
  ["", "txt", "a/b", "α.β"].all fun ext => checkExtensions p ext
