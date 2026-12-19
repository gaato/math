module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finset.Basic

@[expose] public section
namespace NumberTheory

def PrimeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

end NumberTheory
