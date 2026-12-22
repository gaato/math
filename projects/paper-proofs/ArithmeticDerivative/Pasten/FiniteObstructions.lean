module

public import ArithmeticDerivative.Pasten.ExceptionalSums
import Mathlib.Tactic.Linarith

/-! # Finiteness of half-loss failures under asymptotic abc -/

@[expose] public section
namespace ArithmeticDerivative.Pasten

open Filter Real UniqueFactorizationMonoid

/-- The square-root bound from asymptotic abc rules out all sufficiently
large failures, uniformly over the decomposition and the allowed loss δ. -/
theorem finite_obstructions_of_asymptotic_abc
    (habc : ∀ η : ℝ, 0 < η → ∃ H : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      H ≤ log ↑(a+b : ℕ) → (1-η)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ))
    {ε : ℝ} (hε : 0 < ε) : {c : ℕ | Obstruction ε c}.Finite := by
  obtain ⟨C,hC⟩ := small_derivatives_of_asymptotic_abc habc ε hε
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop C))
  refine (Set.finite_Iio N).subset ?_
  rintro c ⟨a,b,ha,hb,hab,h,rfl,δ,hδ,_,hfail⟩
  change a+b < N
  apply lt_of_not_ge
  intro hlarge
  obtain ⟨f,had,hw,hsup,hf⟩ := hC a b ha hb hab h (hN _ hlarge)
  apply hfail
  refine (energy_lt_iff ha hb).mpr ⟨f,⟨had,hw⟩,hsup,fun p => (hf p).trans_le ?_⟩
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ a+b by omega)) (by linarith)

end ArithmeticDerivative.Pasten
