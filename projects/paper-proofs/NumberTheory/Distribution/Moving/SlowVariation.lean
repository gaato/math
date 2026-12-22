module

public import NumberTheory.Distribution.Moving.Means
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a sequence from its ordinary means

A real sequence which changes by o(1) under relative shifts of o(1)
can converge in Cesàro mean only if it converges pointwise. No global
boundedness assumption is needed.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset

def SlowVariation (f : ℕ → ℝ) : Prop :=
  ∀ X Y : ℕ → ℕ, Tendsto X atTop atTop →
    Tendsto (fun n => (Y n:ℝ)/X n) atTop (𝓝 1) →
    Tendsto (fun n => f (Y n) - f (X n)) atTop (𝓝 0)

variable {f : ℕ → ℝ} {a b : ℝ}

theorem SlowVariation.uniform (h : SlowVariation f) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ Ico n ⌊b*n⌋₊, |f i - f n| < ε := by
  by_contra! hn
  let r (n : ℕ) := (1:ℝ)/((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have H (n : ℕ) : ∃ x ≥ n+1, ∃ i ∈ Ico x ⌊(1+r n)*x⌋₊, ε ≤ |f i - f x| := by
    obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (n+1)).and_frequently
      (hn (1+r n) (lt_add_of_pos_right _ (by unfold r; positivity)))).exists
    exact ⟨x,hx,hx'⟩
  choose X hx Y hy hh using H
  have ht := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hx n)) tendsto_id
  have hc : Tendsto (fun n => (Y n:ℝ)/X n) atTop (𝓝 1) := by
    have hu := tendsto_const_nhds (x := (1:ℝ)) |>.add hr
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      have hp : 0 < (X n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hx n)
      exact (one_le_div hp).mpr (Nat.cast_le.mpr (mem_Ico.mp (hy n)).1)
    intro n
    have hp : 0 < (X n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hx n)
    exact (div_le_iff₀ hp).mpr ((Nat.cast_le.mpr (mem_Ico.mp (hy n)).2.le).trans
      (Nat.floor_le (by unfold r; positivity)))
  have hv := (h X Y ht hc).abs
  rw [abs_zero] at hv
  exact he.not_ge (ge_of_tendsto hv (.of_forall hh))

def intervalMean (f : ℕ → ℝ) (b : ℝ) (n : ℕ) :=
  (∑ i ∈ Ico n ⌊b*n⌋₊, f i) / (⌊b*n⌋₊ - (n:ℝ))


private theorem floor_gt (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, n < ⌊b*n⌋₊ := by
  have h := (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans hb.le)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (lt_mem_nhds hb),eventually_gt_atTop 0] with n hn hp
  exact Nat.cast_lt.mp ((one_lt_div (by positivity : 0 < (n:ℝ))).mp hn)

theorem intervalMean_limit (h : Tendsto (cesaro f) atTop (𝓝 a)) (hb : 1 < b) :
    Tendsto (intervalMean f b) atTop (𝓝 a) := by
  have hm := (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans hb.le)).comp
    tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ⌊b*n⌋₊) atTop atTop :=
    tendsto_atTop_mono' _ ((floor_gt hb).mono fun _ hn => hn.le) tendsto_id
  have hh := (((h.comp ht).mul hm).sub h).div (hm.sub_const 1) (sub_pos.mpr hb).ne'
  have he : (a*b-a)/(b-1) = a := (div_eq_iff (sub_pos.mpr hb).ne').mpr (by ring)
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [floor_gt hb,eventually_gt_atTop 0] with n hn hp
  have hp' := lt_trans hp hn
  simp only [Function.comp_apply,intervalMean,sum_Ico_eq_sub f hn.le,cesaro]
  rw [Pi.div_apply,div_mul_div_cancel₀ (by positivity),← sub_div,
    div_sub' (by positivity),mul_one,div_div_div_cancel_right₀ (by positivity)]

theorem SlowVariation.tendsto_iff (h : SlowVariation f) :
    Tendsto (cesaro f) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) := by
  refine ⟨fun hc => Metric.tendsto_nhds.mpr fun ε he => ?_, cesaro_of_limit⟩
  obtain ⟨b,hb,hh⟩ := h.uniform (half_pos he)
  filter_upwards [hh,floor_gt hb,Metric.tendsto_nhds.mp (intervalMean_limit hc hb)
    (ε/2) (half_pos he)] with n hn hgt hl
  have hd : dist (intervalMean f b n) (f n) ≤ ε/2 := by
    have ht : (n:ℝ) < ⌊b*n⌋₊ := by exact_mod_cast hgt
    have hp := sub_pos.mpr ht
    have H := (abs_sum_le_sum_abs (fun i => f i - f n) _).trans
      (sum_le_card_nsmul _ _ _ fun i hi => (hn i hi).le)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Ico,
      Nat.cast_sub hgt.le] at H
    rw [Real.dist_eq,intervalMean,div_sub' hp.ne',abs_div,abs_of_pos hp,
      div_le_iff₀ hp,mul_comm (ε/2)]
    exact H
  rw [dist_comm] at hd
  exact (dist_triangle _ (intervalMean f b n) _).trans_lt (by linarith)

end NumberTheory.Distribution.Moving
