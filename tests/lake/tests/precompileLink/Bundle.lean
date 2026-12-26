import Bundle.Indirect

/-! The initializer of a transitively imported module must run. -/

#eval show IO Unit from do
  unless (← bundleGreeting.get) == "Hello" do
    throw (IO.userError "incorrect greeting")
