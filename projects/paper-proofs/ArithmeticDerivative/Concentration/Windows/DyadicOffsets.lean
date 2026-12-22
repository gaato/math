module

public import ArithmeticDerivative.Concentration.Windows.PatternBounds
public import NumberTheory.Distribution.DyadicPatterns.Alignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary patterns at dyadic offsets in all sufficiently large windows
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical

open DyadicPatterns

variable {m : ℕ} {a : ℝ}

/-- The exponent k can be the integer part of θ log₂ X. Label the
offsets in units of 2^(k-b), so i labels the point z + i/2^b in
coarse grid units. Every subset of 1,...,2^b H is permitted. -/
theorem dyadic_patterns (hm : 0 < m) (K : ℕ) (ha : topRate < a) (b H : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
      base a^k ≤ X → (X:ℝ) ≤ base a^(k+1) → b ≤ k ∧ ∀ F : Finset ℕ,
        ∃ U : Finset ℕ, c * ((X:ℝ)/2^k) ≤ U.card ∧ Realizes (block m K a X) X k b H F U := by
  let t := base a^b / unitScale m
  have hr := unit_pos m
  have hb := base_pos a
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,hd⟩ := patterns hm K ha ht (mul_pos ht hb) (DyadicPatterns.span b H)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  refine ⟨δ/(t*base a),by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (base a^(N+b)))] with X hx k h₁ h₂
  have hk : N+b ≤ k := by
    by_contra! hh
    exact hx.not_ge (h₂.trans (pow_le_pow_right₀ (base_gt ha).le hh))
  have hbk : b ≤ k := by omega
  let j := k-b
  have hs : t*size m a j = base a^k := by
    unfold t
    rw [size_eq,div_mul_eq_mul_div,mul_left_comm,← pow_add]
    rw [show b+j = k by unfold j; omega,mul_div_cancel_left₀ _ hr.ne']
  have hl := (le_div_iff₀ (size_pos m a j)).mpr (hs.le.trans h₁)
  have hh : (X:ℝ) ≤ t*base a*size m a j := by
    rw [mul_right_comm,hs,← pow_succ]
    exact h₂
  have hu := (div_le_iff₀ (size_pos ..)).mpr hh
  refine ⟨hbk,fun F => ?_⟩
  obtain ⟨U,he,hU⟩ := aligned_family (block m K a X) X k b H hbk F
  refine ⟨U,?_,hU⟩
  rw [he]
  refine le_trans ?_ (hN j (by unfold j; omega) X hl hu (shifted b F))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  have hj : j ≤ k := Nat.sub_le ..
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)) ?_
  rw [div_le_iff₀ (by positivity)]
  unfold size at hh
  linarith only [hh]

end ArithmeticDerivative.Collision.Ordinary.Windows
