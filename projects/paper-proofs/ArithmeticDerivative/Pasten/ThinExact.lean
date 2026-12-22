module

public import ArithmeticDerivative.Pasten.SquarePlusOne
public import ArithmeticDerivative.Pasten.ThinHigher
public import ArithmeticDerivative.Pasten.ThinSquare
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The exact minimum on the entire thin locus

At either neighbour x of q^j, rad(x) < q suffices for the divisibility
obstruction to be sharp. This has no lower cutoff on the size of the sum.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open UniqueFactorizationMonoid

variable {x q j a b : ℕ}

theorem Neighbours.exact_of_small_radical (h : Neighbours x q j) (ha : 0 < a) (hb : 0 < b)
    (t : Layout a b x (q^j) 1) (hr : radical x < q) :
    energy a b = ↑(minDigit x (powerCoeff q j)) := by
  rcases h.2.2.1.eq_or_lt with rfl | hj
  · rcases h.2.2.2 with hx|hx
    · exact h.exact_of_square_minus ha hb t hx hr
    have hq : 5 ≤ q := by
      have hp := h.1
      have hq := h.2.1
      by_contra! hlt
      rw [← hx,Nat.radical_eq_prod_primeFactors] at hr
      interval_cases q
      · exact absurd hr (by decide +kernel)
      exact absurd hp (by decide)
    exact (h.exact_of_square_plus ha hb t hx.symm hq
      (by nlinarith [Nat.pow_le_pow_left hr.le 2])).1
  exact h.exact_of_higher ha hb t hj hr

/-- The minimum for the unit sum, in the orientation used in the paper. -/
theorem Neighbours.energy_min (h : Neighbours x q j) (hr : radical x < q) :
    energy 1 (min x (q^j)) = ↑(minDigit x (powerCoeff q j)) := by
  have hx := h.one_lt
  have hq := pow_pos h.1.pos j
  have he := h.2.2.2
  exact h.exact_of_small_radical Nat.one_pos (by omega) (h.layout_of_unit (by omega)
    (Or.inl rfl)) hr

/-- Every triple excluded by the elementary half-loss construction
has a prime-power representation with an explicit minimum. -/
theorem Thin.exact (ht : Thin a b) :
    ∃ x q j : ℕ, Neighbours x q j ∧ Layout a b x (q^j) 1 ∧ radical x < q ∧
      energy a b = ↑(minDigit x (powerCoeff q j)) := by
  obtain ⟨x,q,j,h,hm,hr,h₁⟩ := ht
  have t := h.layout_of_unit hm h₁
  have hx := h.one_lt
  exact ⟨x,q,j,h,t,hr,h.exact_of_small_radical (by omega) (by omega) t hr⟩

end ArithmeticDerivative.Pasten
