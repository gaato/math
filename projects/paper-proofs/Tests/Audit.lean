module

public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# A shared check on transitive axiom dependencies

The test drivers load the whole environment, including private imports, so this
check also covers the implementation of the optional proof.
-/

open Lean

public meta def Tests.audit (root : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on an unexpected axiom {ax}"
        checked := checked + 1
  if checked == 0 then
    throwError "The audit did not find the {root} library"
  logInfo m!"Checked the axiom dependencies of {checked} declarations in {root}."
