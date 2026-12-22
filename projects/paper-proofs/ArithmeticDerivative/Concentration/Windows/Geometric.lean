module

public import ArithmeticDerivative.Concentration.Windows.AtomMasses
public import NumberTheory.Distribution.DyadicGaps.Distinguish
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No individual gap law on a full geometric sequence

The geometric progression fixes the phase of the counting function.
For large fixed offsets b, the exponents n!+b and n!+b+1 give different
masses at the same point. A bounded continuous test detects the difference.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Real Filter Topology NumberTheory.Distribution.DyadicGaps Phase

variable {m : ℕ} {a t : ℝ}

/-- Here the two laws use units 2^(n!) and 2^(n!+1), so their common
physical grid has mesh parameter t^(-θ)/2^b. At its unit point the
second limiting law has strictly greater mass. -/
theorem geometric_atoms (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    ∀ᶠ b : ℕ in atTop, ∃ p₀ p₁ : ℚ → ℝ,
      AtomicLimit (block m K a) (topRate/a) (fun n => ⌊t*base a^(n.factorial+b)⌋₊)
        Nat.factorial ((t ^ (topRate/a))⁻¹ / 2^b) p₀ ∧
      AtomicLimit (block m K a) (topRate/a) (fun n => ⌊t*base a^(n.factorial+(b+1))⌋₊)
        (fun n => n.factorial+1) ((t ^ (topRate/a))⁻¹ / 2^b) p₁ ∧ p₀ 1 < p₁ 1 := by
  have hu := unit_pos m
  have hb := base_pos a
  have h : Tendsto (fun b : ℕ => t*base a^b / unitScale m) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (base_gt ha)).const_mul_atTop ht).atTop_div_const hu
  filter_upwards [h.eventually (factorial_separation hm K ha)] with b h'
  have hw (v : ℕ) :
      window m a (t*base a^b / unitScale m) v = ⌊t * base a ^ (v+b)⌋₊ := by
    rw [window,limitX,size_eq,← mul_assoc,div_mul_cancel₀ _ hu.ne',pow_add]
    congr 1
    ring
  have hs : ((t*base a^b / unitScale m * unitScale m) ^ (topRate/a))⁻¹ =
      (t ^ (topRate/a))⁻¹ / 2^b := by
    rw [div_mul_cancel₀ _ hu.ne',mul_rpow ht.le (pow_pos hb b).le,
      ← Real.rpow_natCast_mul hb.le,mul_comm (b:ℝ),Real.rpow_mul_natCast hb.le,base_theta ha,
      mul_inv,div_eq_mul_inv _ ((2:ℝ)^b)]
  simpa only [hw,hs,show ∀ n : ℕ, n+1+b = n+(b+1) from fun n => by omega] using h'

/-- Even when the starting phase t is fixed, the laws on all geometric
windows fail to converge weakly. -/
theorem no_geometric_gap_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ c : ℝ,
      ¬ Tendsto (fun k : ℕ => average (block m K a ⌊t*base a^k⌋₊)
        ((⌊t*base a^k⌋₊:ℝ)^(topRate/a)) f) atTop (𝓝 c) := by
  obtain ⟨b,p₀,p₁,h₀,h₁,hp⟩ := (geometric_atoms hm K ha ht).exists
  obtain ⟨f,hf,hg,x,y,hxy,hx,hy⟩ := h₀.distinguish h₁ (by positivity) hp
  refine ⟨f,hf,hg,fun c hc => hxy.ne ?_⟩
  exact (tendsto_nhds_unique hx (hc.comp (factorial_top b))).trans
    (tendsto_nhds_unique (hc.comp (factorial_top (b+1))) hy)

end ArithmeticDerivative.Collision.Ordinary.Windows
