module

public import NumberTheory.Counting.RadicalValues.Uniform
public import NumberTheory.Counting.PowerNeighbours.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbours of arbitrary perfect powers with a fixed radical cutoff
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid

/-- A maximum is counted once regardless of the number of representations. -/
def NextToPower (Y c : ℕ) : Prop :=
  ∃ q j x : ℕ, 1 < q ∧ 2 ≤ j ∧ 0 < x ∧ radical x ≤ Y ∧
    (q^j+1 = x ∨ x+1 = q^j) ∧ max x (q^j) = c

def neighbours (X Y : ℕ) := (Icc 1 X).filter (NextToPower Y)

end NumberTheory.Counting.RadicalValues
