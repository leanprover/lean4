module

/-! # Plugin facet of a running custom target (#15435)

This library loads `delayed:shared` as a plugin, where `delayed` is a custom target whose job has
not finished when Lake fetches the plugin.
-/
