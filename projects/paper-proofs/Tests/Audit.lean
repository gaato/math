module

public meta import Lean.Elab.Command
meta import all Lean.Util.CollectAxioms

/-!
# A shared check on transitive axiom dependencies

Module interfaces can hide theorem bodies and private helpers. Reload the
entry point at the private level so the audit sees the entire import closure.
-/

open Lean

public meta def Tests.audit (entry : Name) (roots : List Name)
    (references : Array Name := #[]) : Elab.Command.CommandElabM Unit := do
  let env ← importModules #[{ module := entry }] {} (level := .private)
  for name in references do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Expected a theorem for {name}"
  unless references.isEmpty do
    logInfo m!"Checked {references.size} theorem references."
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let mut names := #[]
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if root.isPrefixOf mod then
        names := names ++ data.constNames
    if names.isEmpty then
      throwError "The audit did not find the {root} library"
    -- The fresh environment has no extension cache. Share Lean's traversal
    -- across all declarations in the library instead of walking Mathlib anew.
    let deps := CollectAxioms.runM env do
      names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
    for name in names, axs in deps do
      for ax in axs do
        unless allowed.contains ax do
          throwError "{name} depends on an unexpected axiom {ax}"
    logInfo m!"Checked the axiom dependencies of {names.size} declarations in {root}."
