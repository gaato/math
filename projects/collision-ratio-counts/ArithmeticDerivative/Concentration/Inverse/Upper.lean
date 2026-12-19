module

public import ArithmeticDerivative.Concentration.Inverse.Criterion
public import ArithmeticDerivative.Concentration.Inverse.Moment
public import ArithmeticDerivative.Concentration.CollisionThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting inverse-index successes from above

In a block X/2 < n ≤ X the top endpoint forces the multiplicative
weight 4^L(n) to reach a constant times X^(H/a). Its uniform tail
estimate then counts the entire block.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution Finset Real

variable {n m K X : ℕ} {a : ℝ}

/-- Number of positive reduced indices up to X covering the entire
interval with strict tolerance a/n. -/
def inverseCount (m K : ℕ) (a : ℝ) (X : ℕ) :=
  total (fun n => bit (Covers m K (a/n) n)) X

open Classical in
theorem inverseCount_card (m K : ℕ) (a : ℝ) (X : ℕ) :
    inverseCount m K a X =
      ((Ioc 0 X).filter fun n : ℕ => Covers m K (a/n) n).card := by
  have he (n : ℕ) : bit (Covers m K (a/n) n) = if Covers m K (a/n) n then 1 else 0 := by
    by_cases h : Covers m K (a/n) n <;> simp [h]
  simp only [inverseCount,total,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Covers.block_weight (h : Covers m K (a/n) n) (ha : topRate ≤ a)
    (hx : X/2 < n) (hX : 0 < X) :
    (X:ℝ)^(topRate/a) / (2*exp 1) ≤ slopeWeight n := by
  have ht := topRate_pos
  have ha' := ht.trans_le ha
  have hn : 0 < n := by omega
  have hl := log_le_log (by positivity : 0 < (X:ℝ))
    (by exact_mod_cast ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hx).le :
      (X:ℝ) ≤ (n:ℝ)*2)
  rw [log_mul (by positivity) (by norm_num)] at hl
  rw [slopeWeight,← slope_eq hn,div_le_iff₀ (by positivity),
    rpow_def_of_pos (by positivity),← exp_log (show (0:ℝ) < 2 by norm_num),
    ← exp_add,← exp_add,exp_le_exp]
  linarith only [h.inverse_slope ha,
    mul_le_mul_of_nonneg_left hl (div_pos ht ha').le,
    mul_le_mul_of_nonneg_right ((div_le_one ha').mpr ha) (log_pos (by norm_num : (1:ℝ)<2)).le]

/-- The upper bound uses only the top endpoint. No divisibility
hypothesis on the modulus is needed in this direction. -/
theorem inverse_upper (m K : ℕ) (ha : topRate < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, inverseCount m K a X ≤ C*(X:ℝ)^(1-topRate/a) := by
  obtain ⟨C,hC,h⟩ := weight_tail
  have ha' := topRate_pos.trans ha
  have hb := sub_pos.mpr ((div_lt_one ha').mpr ha)
  apply total_of_blocks hb (show 0 < C*(2*exp 1) by positivity)
  intro X hX
  let T := (X:ℝ)^(topRate/a) / (2*exp 1)
  have ht : 0 < T := by unfold T; positivity
  have h₁ : (∑ n ∈ Ioc (X/2) X, bit (Covers m K (a/n) n)) ≤
      total (fun n => bit (T ≤ slopeWeight n)) X := by
    refine sum_le_sum_of_injOn id (fun _ _ _ _ he => he) ?_ ?_ (fun _ _ _ => bit_nonneg _)
    · simpa using (Ioc_subset_Ioc (Nat.zero_le (X/2)) (le_refl X))
    intro n hn
    by_cases hc : Covers m K (a/n) n
    · rw [bit_yes hc, id_eq, bit_yes (hc.block_weight ha.le (mem_Ioc.mp hn).1 hX)]
    rw [bit_no hc]
    exact bit_nonneg _
  refine h₁.trans (((le_div_iff₀' ht).mpr (h X ht)).trans_eq ?_)
  rw [rpow_sub (by positivity),rpow_one]
  unfold T
  rw [div_div_eq_mul_div]
  ring

end ArithmeticDerivative.Collision.Ordinary
