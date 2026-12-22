import PaperProofs
import Tests.Pasten
import Tests.Audit
import Tests.References

-- Module interfaces hide proof bodies. Use the full environment for this
-- check so a theorem cannot be replaced by an assumption.
open Lean in
run_cmd do
  let env ← getEnv
  for name in Tests.references do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Expected a theorem for {name}"
  logInfo m!"Checked {Tests.references.size} theorem references."
  Tests.audit `ArithmeticDerivative
  Tests.audit `NumberTheory
