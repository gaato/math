module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform accuracy estimates for the ordinary derivative

The largest rate requires precision of order log(n)/d at a linear
drop d. The least gap allowed by m attains this to leading order.
The endpoint test then covers all intermediate targets.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {n m K : ℕ} {ε : ℝ}

/-- Necessary precision, using the upper bound on the left rate. -/
theorem Covers.precision (h : Covers m K ε n) :
    topRate ^ 2 * log n - topRate * slope rule n <
      ε * (decline n + topRate * log n) := by
  obtain ⟨c,g⟩ := h topRate ⟨topRate_pos.le,le_rfl⟩
  have hn : 1 < n := by have := g.index; omega
  have h₁ : (topRate-ε) * (decline n * log 4 + log n) < decline n + slope rule (n+1) := by
    rcases le_total ε topRate with he|he
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_right (log_pair (by omega)) _) (sub_nonneg.mpr he)) (top_test g)
    have hv := log_nonneg (by exact_mod_cast hn.le : (1:ℝ) ≤ n)
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (add_nonneg (mul_nonneg h.nonneg log_four_pos.le) hv))
      ((Nat.cast_nonneg K).trans_lt (((hit_iff hn).mp g).2.2.2.2.1))
  have h₂ := h₁.trans_le (add_le_add_right (slope_fall (by omega) h.nonneg) _)
  linarith only [mul_lt_mul_of_pos_left h₂ topRate_pos,
    congrArg (fun z => z * (topRate-ε) * decline n) topRate_log]

/-- The arithmetic cost of m is at most the fixed quantity
log(stableMod m) on the log scale. -/
theorem sufficient (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : ℕ} {ε : ℝ}, K+1 < n → 0 < ε →
      (required m:ℝ) < decline n → (K:ℝ) < decline n →
      topRate^2 * (log ↑(n+1) + log (stableMod m)) < ε * decline n →
      Covers m K ε n := by
  filter_upwards [endpoints hm] with n hall K ε hn he hd hk hp
  have hK := hk.trans_le (le_add_of_nonneg_right (slope_nonneg (n+1)))
  refine (hall K ε).mpr ⟨zero_of_free hm hn he hK hd,?_⟩
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((Nat.cast_nonneg _).trans hd.le))
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hmd : required m ≤ d := by rw [hde] at hd; exact_mod_cast hd.le
  let a := stableMod m * 4^(d-required m)
  obtain ⟨ha,hma,hsa⟩ := (minimum_multiple hm hmd).1
  have hs : slope rule a = decline n := hsa.trans hde.symm
  refine ⟨a,hit_top hn ha hma hs hK he ?_⟩
  have hl : log a ≤ decline n * log 4 + log (stableMod m) := by
    have := stableMod_pos m
    unfold a
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),log_four_pow,hde,add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le d (required m)) log_four_pos.le) _
  have hv := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  have ht := topRate_pos
  have h₁ := slope_le_log ha
  change slope rule a ≤ _ at h₁
  rw [hs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hl ht.le
  have h₃ : topRate * (log ↑(n+1) + log (stableMod m)) < ε * log a := by
    apply (mul_lt_mul_iff_right₀ ht).mp
    linarith only [hp,mul_le_mul_of_nonneg_left h₁ he.le]
  linarith only [h₂,h₃,mul_nonneg he.le hv,slope_nonneg (n+1),
    congrArg (fun z => z * decline n) topRate_log]

end ArithmeticDerivative.Collision.Ordinary
