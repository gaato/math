module

public import NumberTheory.Distribution.DyadicGaps.Atomic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distinguishing two atomic limits by a continuous test

The countable grid can be dense. Different masses at one point still
give a bounded continuous test with different limiting expectations.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Filter Topology

variable {u θ : ℝ} {s : ℕ → Finset ℕ} {X k Y l : ℕ → ℕ} {p q : ℚ → ℝ}

private def peak (a : ℝ) (n : ℕ) (x : ℝ) := max 0 (1 - n*|x-a|)

private theorem peak_mem (a : ℝ) (n : ℕ) (x : ℝ) : peak a n x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (by positivity))⟩

private theorem peak_limit (hu : 0 < u) (hp : ∀ d, 0 ≤ p d) (hs : HasSum p 1) (z : ℚ) :
    Tendsto (fun n => ∑' d : ℚ, p d * peak (u*z) n (u*d)) atTop (𝓝 (p z)) := by
  let F (n : ℕ) (d : ℚ) := p d * peak (u*z) n (u*d)
  let g (d : ℚ) := if z = d then p z else 0
  have he : ∑' d, g d = p z := tsum_ite_eq' z (fun _ => p z)
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence (f := F) hs.summable ?_ ?_
  · intro d
    apply tendsto_const_nhds.congr'
    by_cases hd : z = d
    · subst d
      simp [g,F,peak]
    have h' : 0 < |u*d-u*z| := abs_pos.mpr (sub_ne_zero.mpr
      (fun e => hd (by exact_mod_cast (mul_left_cancel₀ hu.ne' e).symm)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1:ℝ)/|u*d-u*z|))] with n hn
    have hh := sub_nonpos.mpr ((div_le_iff₀ h').mp hn)
    simp only [g,hd,ite_false,F,peak,max_eq_left hh,mul_zero]
  filter_upwards with n d
  obtain ⟨h₀,h₁⟩ := peak_mem (u*z) n (u*d)
  unfold F
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp d) h₀)]
  exact mul_le_of_le_one_right (hp d) h₁

theorem AtomicLimit.distinguish (hp : AtomicLimit s θ X k u p)
    (hq : AtomicLimit s θ Y l u q) (hu : 0 < u) {z : ℚ} (hz : p z < q z) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∃ a b : ℝ, a < b ∧
        Tendsto (fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop (𝓝 a) ∧
        Tendsto (fun n => average (s (Y n)) ((Y n:ℝ)^θ) f) atTop (𝓝 b) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hz
  obtain ⟨n,hn,hn'⟩ := (((peak_limit hu hp.nonneg hp.total z).eventually
    (gt_mem_nhds hd)).and ((peak_limit hu hq.nonneg hq.total z).eventually
      (lt_mem_nhds hd'))).exists
  have hh : Continuous (peak (u*z) n) :=
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const).abs))
  exact ⟨_,hh,peak_mem _ _,_,_,lt_trans hn hn',hp.weak _ hh (peak_mem _ _),hq.weak _ hh (peak_mem _ _)⟩

end NumberTheory.Distribution.DyadicGaps
