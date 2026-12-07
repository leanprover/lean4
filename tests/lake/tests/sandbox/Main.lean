/-!
A program for the `sandbox` test to run: it prints variables that tell whether it runs inside the
sandbox.
-/

def main (args : List String) : IO UInt32 := do
  let var (name : String) : IO String := return (← IO.getEnv name).getD ""
  IO.println s!"secret={← var "SANDBOX_TEST_SECRET"} key={← var "LAKE_CACHE_KEY"} \
    sandbox={← var "LAKE_SANDBOX"} nosandbox={← var "LAKE_INADVISABLY_NO_SANDBOX"} \
    cache={← var "LAKE_CACHE_DIR"}"
  return if args.isEmpty then 0 else 4
