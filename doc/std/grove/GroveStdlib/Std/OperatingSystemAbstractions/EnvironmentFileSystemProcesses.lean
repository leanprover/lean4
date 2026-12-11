/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.OperatingSystemAbstractions

namespace EnvironmentFileSystemProcesses

end EnvironmentFileSystemProcesses

def environmentFileSystemProcesses : Section where
  id := "environment-filesystem-processes"
  title := "Environment, file system, processes"
  types := #[
    ``System.FilePath, ``System.SearchPath, ``IO.FS.Mode, ``IO.FS.DirEntry, ``IO.FS.FileType,
    ``IO.FS.SystemTime, ``IO.FS.Metadata, ``IO.Process.Stdio, ``IO.Process.Stdio.toHandleType,
    ``IO.Process.StdioConfig, ``IO.Process.SpawnArgs, ``IO.Process.Child, ``IO.Process.Output,
    ``IO.Process.BinOutput, ``IO.AccessRight, ``IO.FileRight, ``Std.IO.Process.ResourceUsageStats,
    ``Std.IO.Process.PId,
    ``Std.Async.System.GroupId, ``Std.Async.System.UserId, ``Std.Async.System.SystemUser,
    ``Std.Async.System.GroupInfo, ``Std.Async.System.CPUTimes, ``Std.Async.System.CPUInfo,
    ``Std.Async.System.OSInfo, ``Std.Async.System.Environment
  ]

end GroveStdlib.Std.OperatingSystemAbstractions