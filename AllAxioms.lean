import HolmesConsistencyDraft
import MathlibFinal
import MathlibContinuation
import MathlibSourceCon

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let integration : List Name := [`MathlibFilter, `MathlibFilterV2, `MathlibContinuation,
    `MathlibSourceCon, `MathlibFinal, `HolmesConsistencyDraft]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := modules[idx.toNat]? | continue
    if (`Holmes).isPrefixOf mod || integration.contains mod then
      let dependencies ← collectAxioms name
      liftIO (IO.println s!"{mod} {name}: {dependencies.toList}")
      for axiomName in dependencies do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      count := count + 1
  liftIO (IO.println s!"Audited {count} repository declarations")
