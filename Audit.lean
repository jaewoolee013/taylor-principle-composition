import BLP
import Double
import Lean

open Lean
set_option autoImplicit false
set_option maxHeartbeats 24000000

-- Check all project declarations, including the example with a repeated root.
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if (`BLP).isPrefixOf mn || mn == `Double then
        if !seen.contains mn then
          seen := seen.push mn
          logInfo m!"MODULE {mn}"
        total := total + 1
        if ci.isUnsafe || ci.isPartial then
          throwError "unsafe or partial declaration {mn} {n}"
        if let .axiomInfo _ := ci then
          throwError "disallowed local axiom {n}"
        let deps ← Lean.collectAxioms n
        for a in deps do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "disallowed dependency {a} in {n}"
        if let .thmInfo _ := ci then
          thms := thms + 1
  if thms < 764 || seen.size != 60 || !seen.contains `Double then
    throwError "incomplete imports"
  logInfo m!"AUDIT modules={seen.size} declarations={total} theorems={thms} unsafe_or_partial=0"
