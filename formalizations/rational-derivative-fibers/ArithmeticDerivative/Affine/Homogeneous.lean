module

public import ArithmeticDerivative.Affine.Rarity
public import NumberTheory.Counting.Rankin
public import ArithmeticDerivative.IntegralSlope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Counting all integral logarithmic derivatives simultaneously

The loss for each prime divided by t tends to zero. It is dominated
by the same prime majorant as in the natural boundary proof.
-/

@[expose] public section
namespace ArithmeticDerivative.Affine

open NumberTheory NumberTheory.PrimeSeries NumberTheory.Counting

noncomputable section
open Finset Real Filter Topology IntegralSlope Rankin
open scoped Classical

variable {N : ℕ} {s : Finset ℕ} {A δ ε : ℝ}

theorem removes_self_powers : Removes (fun n => n ∣ D n) id := by
  intro p hp
  refine ⟨hp.pos,fun n he hd => ?_⟩
  obtain ⟨m,rfl⟩ := self_power hp hd he
  refine ⟨dvd_mul_right ..,?_⟩
  simpa [Nat.mul_div_cancel_left _ (pow_pos hp.pos p)] using (remove_power hp).mp he

theorem loss_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => loss (c/t) / t) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => 1+t/c) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hc)
  have ht := (tendsto_pow_log_div_mul_add_atTop c (-c) 1 hc.ne').comp hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_nonneg (loss_nonneg (by positivity)) ht.le
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hc' : 0 < c/t := by positivity
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hc')
  rw [Function.comp_apply,pow_one,show c*(1+t/c)+ -c = t by field_simp; ring]
  refine div_le_div_of_nonneg_right (log_le_log (by positivity) (add_le_add le_rfl ?_)) ht.le
  rw [← one_div_div c t]
  exact div_le_div_of_nonneg_left zero_le_one hc' (by linarith [add_one_le_exp (c/t)])

def primeLoss (t : ℝ) (i : ℕ) := loss (p i * lp i / t) / t

theorem primeLoss_bound {t : ℝ} (ht : 0 < t) (i : ℕ) :
    0 ≤ primeLoss t i ∧ primeLoss t i ≤ 1 / ((p i:ℝ)*lp i) := by
  have hi := p_pos i
  have hl := lp_pos i
  refine ⟨div_nonneg (loss_nonneg (by positivity)) ht.le,?_⟩
  exact (div_le_div_of_nonneg_right (loss_majorant (by positivity)) ht.le).trans (by field_simp; exact le_rfl)

theorem primeLoss_limit : Tendsto (fun t : ℝ => ∑' i, primeLoss t i) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence (f := primeLoss) (g := fun _ => 0)
    prime_majorant (fun i => loss_limit (mul_pos (p_pos i) (lp_pos i))) (by
      filter_upwards [eventually_gt_atTop 0] with t ht i
      rw [norm_of_nonneg (primeLoss_bound ht i).1]
      exact (primeLoss_bound ht i).2)
  simpa using ht

theorem primeLoss_sum (hs : PrimeSet s) {t : ℝ} (ht : 0 < t) :
    (∑ q ∈ s, loss (q * log q * (1/t))) / t ≤ ∑' i, primeLoss t i := by
  have hsum := prime_majorant.of_nonneg_of_le (fun i => (primeLoss_bound ht i).1)
    (fun i => (primeLoss_bound ht i).2)
  have hi : Set.InjOn (Nat.count Nat.Prime) s := by
    intro a ha b hb he
    have hv := congrArg (Nat.nth Nat.Prime) he
    rwa [Nat.nth_count (hs a ha),Nat.nth_count (hs b hb)] at hv
  refine le_trans ?_ (hsum.sum_le_tsum (s.image (Nat.count Nat.Prime))
    (fun i _ => (primeLoss_bound ht i).1))
  rw [sum_image hi,sum_div]
  apply sum_le_sum
  intro q hq
  simp [primeLoss,lp,p,Nat.nth_count (hs q hq),div_eq_mul_inv]

theorem homogeneous_estimate (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    (count (fun n => n ∣ D n) N:ℝ) ≤ exp (log N / t + (∑' i, primeLoss t i) * t) := by
  let s := primesBelow (N+1)
  have hs : PrimeSet s := fun _ h => (mem_primesBelow.mp h).2
  refine le_trans (card_bound removes_self_powers hs (show 0 < 1/t by positivity) hN ?_) ?_
  · intro n hn
    simp only [supported,mem_filter] at hn ⊢
    obtain ⟨hn,hd⟩ := hn
    refine ⟨hn,hd,fun p hp => ?_⟩
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_primesBelow.mpr ⟨Nat.lt_succ_of_le
      ((Nat.le_of_dvd hl (Nat.dvd_of_mem_primeFactors hp)).trans hu),Nat.prime_of_mem_primeFactors hp⟩
  rw [mul_one_div]
  exact exp_le_exp.mpr (add_le_add le_rfl ((div_le_iff₀ ht).mp (primeLoss_sum hs ht)))

/-- Uniform in the cutoff. In particular one can apply this to N^v
for a fixed v, with t the square root of log N. -/
theorem homogeneous_small (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, 0 < N → log N ≤ A*t^2 →
      (count (fun n => n ∣ D n) N:ℝ) ≤ exp (ε*t) := by
  let c := 2*A/ε
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun t : ℝ => c*t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 0,(primeLoss_limit.comp ht).eventually
    (gt_mem_nhds (show 0 < ε/(2*c) by positivity))] with t ht hr N hN hl
  refine (homogeneous_estimate hN (show 0 < c*t by positivity)).trans (exp_le_exp.mpr ?_)
  rw [Function.comp_apply] at hr
  have h₁ : log N / (c*t) ≤ ε*t/2 := by
    rw [div_le_iff₀ (by positivity)]
    refine hl.trans (le_of_eq ?_)
    unfold c
    field_simp
  have h₂ := mul_le_mul_of_nonneg_right hr.le (by positivity : 0 ≤ c*t)
  rw [show ε/(2*c)*(c*t) = ε*t/2 by field_simp] at h₂
  linarith

theorem homogeneous_bound (hd : 0 < δ) :
    ∃ C : ℝ, ∀ N : ℕ, (count (fun n => n ∣ D n) N:ℝ) / (N:ℝ)^δ ≤ C := by
  let t := 1/δ
  have ht : 0 < t := by unfold t; positivity
  refine ⟨exp ((∑' i, primeLoss t i) * t),fun N => ?_⟩
  by_cases hN : N = 0
  · subst N; simp [Real.zero_rpow hd.ne',(exp_pos _).le]
  rw [div_le_iff₀' (by positivity),Real.rpow_def_of_pos (by positivity),← exp_add]
  simpa [t] using homogeneous_estimate (Nat.pos_of_ne_zero hN) ht

theorem homogeneous_count (hd : 0 < δ) :
    Tendsto (fun N : ℕ => (count (fun n => n ∣ D n) N:ℝ) / (N:ℝ)^δ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := homogeneous_bound (show 0 < δ/2 by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))) (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Function.comp_apply,show δ = δ/2+δ/2 from by ring]
  conv_rhs => rw [show δ/2+δ/2 = δ from by ring]
  rw [rpow_add (by positivity),← div_div]
  exact div_le_div_of_nonneg_right (hC N) (by positivity)

end

end ArithmeticDerivative.Affine
