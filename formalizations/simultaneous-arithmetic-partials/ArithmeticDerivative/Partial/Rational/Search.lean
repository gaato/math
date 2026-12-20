module

public import ArithmeticDerivative.Weighted.Basic
public import NumberTheory.RationalHeight.Search

/-!
# Finite searches for rational partial derivatives
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.RationalHeight Finset

variable {p : ℕ} {a x : ℚ}

/-- The arithmetic partial derivative at one prime. -/
def dp (p : ℕ) (x : ℚ) :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

theorem dp_eq (hp : p.Prime) (x : ℚ) : dp p x = x*(padicValRat p x : ℚ)/p := by
  rw [dp,padicValRat_def,padicValInt,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem dp_estimate (hp : p.Prime) : Estimate (dp p) p 1 1 := by
  refine ⟨hp.pos,fun x => ⟨_,dp_eq hp x,?_⟩⟩
  simpa using val_bits hp x

/-- Pandey and Saxena's finiteness conclusion for HMT Conjecture 29,
with exponent zero included and a common finite set for all exponents. -/
theorem partial_uniform {p : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ dp p x = a*x^j} :=
  (dp_estimate hp).uniform_finite ha

/-- The search for one partial derivative has a particularly small radius. -/
def solutions (p : ℕ) (a : ℚ) := search (dp p) p 1 1 a

theorem mem_solutions (hp : p.Prime) (ha : a ≠ 0) :
    x ∈ solutions p a ↔ dp p x = a := (dp_estimate hp).mem_search ha

def simultaneous (p q : ℕ) (a b : ℚ) :=
  if a = 0 then (solutions q b).filter (fun x => dp p x = a)
  else (solutions p a).filter (fun x => dp q x = b)

theorem mem_simultaneous {q : ℕ} {b : ℚ} (hp : p.Prime) (hq : q.Prime)
    (h : a ≠ 0 ∨ b ≠ 0) :
    x ∈ simultaneous p q a b ↔ dp p x = a ∧ dp q x = b := by
  unfold simultaneous
  split
  · rename_i ha
    rw [mem_filter,mem_solutions hq (h.resolve_left (not_not.mpr ha)),and_comm]
  rename_i ha
  rw [mem_filter,mem_solutions hp ha]

end ArithmeticDerivative.PartialQ
