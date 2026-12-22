module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of discrete distributions

A pointwise limit of nonnegative weights that retains their total mass
is a limit in total variation. Tests can move along with the weights.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DiscreteMass

open Finset Filter Topology

variable {ι : Type*}

private theorem lower {p : ι → ℝ} {L b : ℝ} {q : ℕ → ι → ℝ} {x : ℕ → ℝ}
    (hl : HasSum p L) (hp : ∀ d, Tendsto (fun n => q n d) atTop (𝓝 (p d)))
    (hq : ∀ᶠ n in atTop, HasSum (q n) (x n) ∧ ∀ d, 0 ≤ q n d) (hb : b < L) :
    ∀ᶠ n in atTop, b < x n := by
  have ht : Tendsto (fun D : Finset ι => ∑ d ∈ D, p d) atTop (𝓝 L) := hl
  obtain ⟨D,hD⟩ := (ht.eventually (lt_mem_nhds hb)).exists
  have h := tendsto_finsetSum D (fun d _ => hp d)
  filter_upwards [hq,h.eventually (lt_mem_nhds hD)] with n hn h'
  exact lt_of_lt_of_le h' (sum_le_hasSum D (fun d _ => hn.2 d) hn.1)

theorem variation {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 1)) {p : ι → ℝ} {q : ℕ → ι → ℝ}
    (hn : ∀ d, 0 ≤ p d) (hl : HasSum p 1)
    (hp : ∀ d, Tendsto (fun n => q n d) atTop (𝓝 (p d)))
    (hq : ∀ᶠ n in atTop, HasSum (q n) (x n) ∧ ∀ d, 0 ≤ q n d) :
    Tendsto (fun n => ∑' d, |q n d - p d|) atTop (𝓝 0) := by
  let g (n : ℕ) (d : ι) := min (q n d) (p d)
  have hg : Tendsto (fun n => ∑' d, g n d) atTop (𝓝 (∑' d, p d)) := by
    apply tendsto_tsum_of_dominated_convergence hl.summable
    · intro d
      simpa only [min_self] using (hp d).min (tendsto_const_nhds (x := p d))
    filter_upwards [hq] with n hq d
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hq.2 d) (hn d))]
    exact min_le_right ..
  rw [hl.tsum_eq] at hg
  have h := (hx.add_const 1).sub (hg.add hg)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hq] with n hq
  have hs : Summable (g n) := .of_nonneg_of_le (fun d => le_min (hq.2 d) (hn d))
    (fun _ => min_le_right ..) hl.summable
  have H := (hq.1.add hl).sub (hs.hasSum.add hs.hasSum)
  symm
  apply HasSum.tsum_eq
  apply H.congr_fun
  intro d
  unfold g
  rcases le_total (q n d) (p d) with h'|h'
  · rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h')]
    ring
  rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
  ring

/-- A discrete form of convergence of integrals with varying measures. -/
theorem test {x y : ℕ → ℝ} {p g : ι → ℝ} {q f : ℕ → ι → ℝ}
    (hx : Tendsto x atTop (𝓝 1)) (hl : HasSum p 1)
    (hn : ∀ d, 0 ≤ g d ∧ g d ≤ p d)
    (h₁ : ∀ d, Tendsto (fun n => q n d) atTop (𝓝 (p d)))
    (h₂ : ∀ d, Tendsto (fun n => f n d) atTop (𝓝 (g d)))
    (hq : ∀ᶠ n in atTop, HasSum (q n) (x n) ∧ HasSum (f n) (y n) ∧
      ∀ d, 0 ≤ f n d ∧ f n d ≤ q n d) :
    Tendsto y atTop (𝓝 (∑' d, g d)) := by
  have hs : Summable g := .of_nonneg_of_le (fun d => (hn d).1)
    (fun d => (hn d).2) hl.summable
  refine tendsto_order.mpr ⟨fun _ hb => lower hs.hasSum h₂
    (hq.mono fun _ h => ⟨h.2.1,fun d => (h.2.2 d).1⟩) hb,?_⟩
  intro b hb
  let δ := (b - ∑' d, g d)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hb)
  have H := lower (hl.sub hs.hasSum) (fun d => (h₁ d).sub (h₂ d))
    (hq.mono fun n h => ⟨h.1.sub h.2.1,fun d => sub_nonneg.mpr (h.2.2 d).2⟩)
    (show 1 - (∑' d, g d) - δ < 1 - ∑' d, g d by linarith)
  filter_upwards [H,hx.eventually (gt_mem_nhds (show 1 < 1+δ by linarith))] with n h h'
  change 1 - (∑' d, g d) - δ < x n - y n at h
  unfold δ at h h'
  linarith only [h,h']

end NumberTheory.Distribution.DiscreteMass
