module

public import NumberTheory.Counting.RankinScale
public import NumberTheory.Counting.Rarity
import NumberTheory.Counting.PrimeWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting numbers built out of the blocks p^p

For p ≥ √W the loss in the Rankin product can be summed with
the prime weight log p / p^(1+1/log W).
-/

@[expose] public section
namespace NumberTheory.Rankin
noncomputable section
open Finset Real Filter Topology

variable {a W : ℝ} {p N : ℕ}

/-- Bound the logarithmic loss at both ends of the positive axis. -/
private theorem loss_decay {x : ℝ} (hx : 0 < x) : loss x * (x*x) ≤ 4 := by
  have he := add_one_le_exp (x/2)
  have hm := mul_self_le_mul_self (by linarith : 0 ≤ x/2+1) he
  rw [← exp_add,add_halves] at hm
  refine (mul_le_mul_of_nonneg_right (loss_le hx) (by positivity : 0 ≤ x*x)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hx))]
  linarith

private theorem large_loss (ha : 2 ≤ a) (hw : exp a = W) (hp : p.Prime)
    (hl : a/2 ≤ log p) :
    loss (p * log p * (1/W)) ≤ 48*W/a^2 * (log p * (p:ℝ)^(-(1/a)-1)) := by
  have ha' : 0 < a := by linarith
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hw' : 0 < W := hw ▸ exp_pos _
  have hl' : 1 ≤ log p := by linarith
  let x := p * log p * (1/W)
  have hlog : 0 < log p := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hu : loss x * x * exp (log p/a - 1) ≤ 4 := by
    by_cases h : log p ≤ a
    · have h₁ := exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_one ha').mpr h))
      have h₂ := (le_div_iff₀ hx).mp (loss_majorant hx)
      exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (loss_nonneg hx) hx.le)).trans (by linarith)
    have h₁ : exp (log p/a-1) ≤ x := by
      calc
        _ ≤ exp (log p-a) := by
          rw [exp_le_exp]
          field_simp
          nlinarith
        _ = p/W := by rw [exp_sub,exp_log hp',hw]
        _ ≤ x := by
          unfold x
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hp'.le hl') hw'.le
    exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (loss_nonneg hx) hx.le)).trans
      (by rw [mul_assoc]; exact loss_decay hx)
  rw [exp_sub, div_eq_mul_one_div (log p) a,mul_div_assoc',div_le_iff₀ (exp_pos _)] at hu
  have h₃ : loss x * x * exp (log p * (1/a)) ≤ 12 := by linarith [exp_one_lt_three]
  change loss x ≤ _
  rw [rpow_def_of_pos hp',mul_sub,mul_neg,mul_one,exp_sub,exp_neg,exp_log hp']
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ W * a^2 by positivity)
  unfold x at h₄ ⊢
  field_simp at h₄ ⊢
  apply le_of_mul_le_mul_left _ hlog
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg a), mul_le_mul_of_nonneg_right
    (show a^2 ≤ 4 * (log p)^2 by nlinarith) hw'.le]

private theorem small_loss (ha : 2 ≤ a) (hw : exp a = W) (hp : p.Prime) :
    loss (p * log p * (1/W)) ≤ 2*a := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hw' : 1 ≤ W := hw ▸ one_le_exp_iff.mpr (by linarith)
  have hw₀ : 0 < W := by linarith
  have hl : 1 ≤ p * log p := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) hp₂
    nlinarith [log_two_gt_d9]
  let x := p * log p * (1/W)
  have hx : 1/W ≤ x := le_mul_of_one_le_left (by positivity) hl
  have h : 1/W ≤ exp x-1 := by linarith [add_one_le_exp x]
  have hh := one_div_le_one_div_of_le (by positivity) h
  rw [one_div_one_div] at hh
  have he : 0 < exp x-1 := lt_of_lt_of_le (by positivity) h
  change log (1+1/(exp x-1)) ≤ 2*a
  rw [log_le_iff_le_exp (by positivity),two_mul,exp_add,hw]
  nlinarith [add_one_le_exp a]

private theorem product_cost (hn : 0 < N) (ha : 2 ≤ a) (hw : exp a = W) :
    (∑ p ∈ primesBelow (N+1), loss (p * log p * (1/W))) ≤
      4*a*exp (a/2) + 192*W/a := by
  let S := primesBelow (N+1)
  let low := S.filter fun p : ℕ => log p < a/2
  have ha' : 0 < a := by linarith
  have hw' : 0 < W := hw ▸ exp_pos _
  have hl : (low.card:ℝ) ≤ 2*exp (a/2) := by
    have hs : low ⊆ range ⌈exp (a/2)⌉₊ := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      have hpos := (mem_primesBelow.mp hm).2.pos
      exact mem_range.mpr (Nat.lt_ceil.mpr ((log_lt_iff_lt_exp (by positivity)).mp hp))
    have hc := card_le_card hs
    rw [card_range] at hc
    refine (Nat.cast_le.mpr hc).trans ((Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_)
    linarith [one_le_exp_iff.mpr (by linarith : 0 ≤ a/2)]
  have hsmall : (∑ p ∈ S, if log p < a/2 then 2*a else 0) ≤ 4*a*exp (a/2) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hl ha'.le]
  have hlarge := mul_le_mul_of_nonneg_left (prime_weight_neg hn (by linarith : 1 ≤ a))
    (show 0 ≤ 48*W/a^2 by positivity)
  rw [show 48*W/a^2*(4*a) = 192*W/a by field_simp; norm_num, mul_sum] at hlarge
  refine le_trans ?_ (add_le_add hsmall hlarge)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hpr := (mem_primesBelow.mp hp).2
  split
  · exact (small_loss ha hw hpr).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg (log_natCast_nonneg _) (by positivity))))
  · rw [zero_add]
    exact large_loss ha hw hpr (by linarith)

theorem self_power_bound {P : ℕ → Prop} (h : Removes P id) :
    ∀ᶠ N : ℕ in atTop, (Counting.count P N:ℝ) ≤ exp (194*lossScale N) := by
  filter_upwards [eventually_gt_atTop 1,loglog_top.eventually (eventually_ge_atTop 1),
    ivicScale_top.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp ivicScale_top).eventually (eventually_ge_atTop 2),
    lossScale_budget] with N hn hy hw ha hb
  let a := log (ivicScale N)
  change 2 ≤ a at ha
  have ha' : 0 < a := by linarith
  have hn' : 0 < N := by omega
  have hs : PrimeSet (primesBelow (N+1)) := fun _ h => (mem_primesBelow.mp h).2
  refine (card_bound h hs (show 0 < 1/ivicScale N by positivity) hn' ?_).trans ?_
  · intro n h
    simp only [supported,mem_filter] at h ⊢
    refine ⟨h.1,h.2,fun p hp => ?_⟩
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h.1
    exact mem_primesBelow.mpr ⟨Nat.lt_succ_of_le
      ((Nat.le_of_dvd hl (Nat.dvd_of_mem_primeFactors hp)).trans hu),Nat.prime_of_mem_primeFactors hp⟩
  have hcost := product_cost hn' ha (exp_log hw)
  have hl : log N / ivicScale N ≤ lossScale N := by
    rw [lossScale,div_le_div_iff₀ hw ha',← sq,ivicScale,sq_sqrt
      (mul_nonneg (log_natCast_nonneg _) (by linarith))]
    exact mul_le_mul_of_nonneg_left (scale_bounds hn hy).2 (log_natCast_nonneg _)
  change 32*a*exp (a/2) ≤ lossScale N at hb
  have h₁ : 4*a*exp (a/2) ≤ lossScale N :=
    le_trans (by gcongr; norm_num) hb
  rw [show 192*ivicScale N/a = 192*lossScale N by unfold lossScale a; ring] at hcost
  simp only [id_eq,mul_one_div]
  simp only [mul_one_div] at hcost
  exact exp_le_exp.mpr (by linarith only [hcost,h₁,hl])

end
end NumberTheory.Rankin
