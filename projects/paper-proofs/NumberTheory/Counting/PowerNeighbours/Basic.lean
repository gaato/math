module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Consecutive integers with a perfect power and a small radical
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset UniqueFactorizationMonoid
open scoped Classical

/-- The larger number in a consecutive pair, one of which is a
proper power and the other has radical smaller than the base. -/
def Candidate (c : ℕ) : Prop :=
  ∃ q j x : ℕ, 1 < q ∧ 2 ≤ j ∧ 0 < x ∧ radical x < q ∧
    (q^j+1 = x ∨ x+1 = q^j) ∧ max x (q^j) = c

def candidates (X : ℕ) := (Icc 1 X).filter Candidate

end NumberTheory.Counting.PowerNeighbours
