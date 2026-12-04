import
/-!
Tests that a file whose header does not parse has no imports in the module hierarchy, and that its
file worker records the version as final in the live layer, without rows and without a panic.
-/
def hello := 1
--^ waitForILeans
--^ moduleHierarchyImports
