import RBoundAndMihlin

/-! Lists the declarations of the library which are present in the compiled environment, without
those generated automatically by Lean. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if (`RBoundAndMihlin).isPrefixOf env.header.moduleNames[i.toNat]! then
        if !n.isInternalDetail && !isPrivateName n && (← liftCoreM (findDeclarationRanges? n)).isSome then
          names := names.push n
  logInfo m!"environment: {names.size}\n{"\n".intercalate (names.toList.map toString).mergeSort}"
