module

public import NumberTheory.ResiduePatterns.Approximation
public import NumberTheory.Distribution.Negligible
import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform nonconcentration from marked prime patterns
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory.Distribution
open Finset Filter
open scoped Topology

/-- Uniformly in the center x, even when x depends on N. -/
def Diffuse (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
    mean (fun n => bit (|f n - x| < η)) N < ε

variable {f g : ℕ → ℝ} {c : ℤ}

private theorem bit_bound {η β x a b : ℝ} (h : 0 < η) (he : 2*η = β) :
    bit (|a-x| < η) ≤ bit (|b-x| < β) + |a-b| / η := by
  by_cases ha : |a-x| < η
  · rw [bit_yes ha]
    by_cases hb : |b-x| < β
    · rw [bit_yes hb]
      exact le_add_of_nonneg_right (by positivity)
    rw [bit_no hb,zero_add,le_div_iff₀ h]
    linarith only [abs_sub_le b a x,abs_sub_comm b a,ha,hb,he]
  rw [bit_no ha]
  exact add_nonneg (bit_nonneg _) (by positivity)

theorem ScaledApprox.diffuse (hf : ScaledApprox f) : Diffuse f := by
  obtain ⟨M,hf⟩ := hf
  intro ε he
  obtain ⟨S,hs,hq,hb⟩ := small_blocks M (half_pos he)
  let β := 1/(denominator S:ℝ)/2
  let η := β/2
  have hη : 0 < η := by
    have := denominator_pos hs
    unfold η β
    positivity
  obtain ⟨v,hv,c,hc,d,hd,hp,t,ht,h⟩ := hf S hs hq _ (mul_pos (half_pos he) hη)
  have h₀ := zero_lt_one.trans_le hv
  refine ⟨η/|v|,div_pos hη h₀,?_⟩
  filter_upwards [small_mean hs hd hp hb,eventually_gt_atTop 0] with N hN hn x
  have hh := hN (fun n => |t n - v*x| < β)
    (ht.separates_of_not_dvd hs hc (v*x))
  have heq (n : ℕ) : |f n-x| < η/|v| ↔ |v*f n-v*x| < η := by
    rw [lt_div_iff₀' h₀,← abs_mul,mul_sub]
  simp_rw [heq]
  have hn' : (0:ℝ) < N := by positivity
  rw [mean,total,div_lt_iff₀ hn'] at hh ⊢
  refine lt_of_le_of_lt (sum_le_sum (fun n _ =>
    bit_bound (a := v*f n) (b := t n) (x := v*x) hη (show 2*η = β by unfold η; ring))) ?_
  rw [sum_add_distrib,← Finset.sum_div]
  have hs' : (∑ n ∈ Ioc 0 N, |v*f n - t n|) / η ≤ N * (ε/2) := by
    rw [div_le_iff₀ hη,mul_assoc]
    exact h N
  linarith only [hh,hs']

theorem Approx.diffuse (hf : Approx f c) (hc : c ≠ 0) : Diffuse f :=
  (hf.scaled hc).diffuse

/-- A condition forcing convergence to a single real value holds
only on a set of density zero. -/
theorem Diffuse.sparse (h : Diffuse f) {P : ℕ → Prop} {x : ℝ}
    (hp : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, P n → |f n - x| < η) :
    Density P 0 := by
  apply density_of_mean
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨η,hη,h⟩ := h _ (half_pos he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hp η hη)
  have hl := density_iff_mean.mp (finite_density (P := fun n => n < M) (Set.finite_Iio M))
  filter_upwards [h,hl.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0]
    with N hN ht hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_bit_bounds P hn).1]
  refine lt_of_le_of_lt ?_ ((add_lt_add (hN x) ht).trans_eq (add_halves _))
  unfold mean total
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) (by positivity)
  by_cases hP : P n
  · rw [bit_yes hP]
    rcases lt_or_ge n M with hlt|hge
    · rw [bit_yes hlt]
      exact le_add_of_nonneg_left (bit_nonneg _)
    rw [bit_yes (hM _ hge hP)]
    exact le_add_of_nonneg_right (bit_nonneg _)
  rw [bit_no hP]
  exact add_nonneg (bit_nonneg _) (bit_nonneg _)

theorem Diffuse.shrinking (h : Diffuse f) {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    {P : ℕ → Prop} {x : ℝ} (hp : ∀ᶠ n : ℕ in atTop, P n → |f n - x| ≤ w n) :
    Density P 0 := by
  apply h.sparse (x := x)
  intro η hη
  filter_upwards [hp,hw.eventually (gt_mem_nhds hη)] with n hn hh hP
  exact (hn hP).trans_lt hh

theorem Diffuse.level (hf : Diffuse f) (x : ℝ) : Density (fun n => f n = x) 0 := by
  apply hf.sparse (x := x)
  exact fun η hη => .of_forall fun _ he => by simpa [he]

end NumberTheory.ResiduePatterns
