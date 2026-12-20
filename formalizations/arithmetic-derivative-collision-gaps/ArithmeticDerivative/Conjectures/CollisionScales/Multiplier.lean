module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Tuning
import ArithmeticDerivative.Conjectures.CollisionIndices.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling a large drop to a prescribed positive rate

If d = D(n) - D(n+1) is of order n log n, a multiplier with slope d
and log c = d/r + O(1) gives both inputs rate r in the limit.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Scale

open Real Filter Topology Edge

variable {n c u : ℕ → ℕ} {m : ℕ} {r τ α : ℝ}

private theorem multiples (hm : 0 < m) (hr : 0 < r) (hu : r ≤ topRate) :
    ∃ B : ℝ, ∀ᶠ d : ℕ in atTop, ∃ c : ℕ, 0 < c ∧ m ∣ c ∧
      slope rule c = d ∧ d / r ≤ log c ∧ log c ≤ d / r + B := by
  obtain ⟨B,_,h⟩ := multiple_mesh hm
  refine ⟨B,?_⟩
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4/r))] with d hd hi
  apply hd
  · rw [le_div_iff₀ hr, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_left hu pos4.le).trans_eq top_four)
  · rw [div_le_div_iff₀ hr (by norm_num : (0:ℝ) < 4),sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hi) (by positivity)

theorem multiplier (hm : 0 < m) (hr : 0 < r) (hu : r ≤ topRate) (ht : 0 < τ)
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => decline (n i) / ((n i:ℝ)*log (n i))) atTop (𝓝 (r*τ))) :
    ∃ c : ℕ → ℕ, (∀ i, 0 < c i) ∧ (∀ i, m ∣ c i) ∧
      (∀ᶠ i in atTop, slope rule (c i) = decline (n i)) ∧
      Tendsto (fun i => log (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ) := by
  let d (i : ℕ) := D (n i) - D (n i+1)
  have hg : Tendsto (fun i => (n i:ℝ)*log (n i)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).atTop_mul_atTop₀ (log_top hn)
  have hv : Tendsto (fun i => decline (n i)) atTop atTop := by
    refine (hs.pos_mul_atTop (mul_pos hr ht) hg).congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have he : ∀ᶠ i in atTop, (d i:ℝ) = decline (n i) := by
    filter_upwards [hv.eventually (eventually_ge_atTop 0)] with i hi
    exact Nat.cast_sub (decline_nonneg.mp hi)
  have hd : Tendsto d atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mp (hv.congr' (EventuallyEq.symm he))
  obtain ⟨B,hB⟩ := multiples hm hr hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  choose c hc hm' h₁ h₂ h₃ using fun i => hN (max N (d i)) (le_max_left ..)
  have he' : ∀ᶠ i in atTop, (↑(max N (d i)) : ℝ) = decline (n i) := by
    filter_upwards [he,hd.eventually (eventually_ge_atTop N)] with i hi hi'
    rwa [max_eq_right hi']
  refine ⟨c,hc,hm',he'.mono fun i hi => (h₁ i).trans hi,?_⟩
  have hl : Tendsto (fun i => decline (n i) / r / ((n i:ℝ)*log (n i))) atTop (𝓝 τ) := by
    have h := hs.div_const r
    rw [mul_div_cancel_left₀ _ hr.ne'] at h
    exact h.congr (fun i => div_right_comm ..)
  have hh := hl.add (hg.const_div_atTop B)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [he',hg.eventually (eventually_ge_atTop 0)] with i hi hi'
    rw [← hi]
    exact div_le_div_of_nonneg_right (h₂ i) hi'
  filter_upwards [he',hg.eventually (eventually_ge_atTop 0)] with i hi hi'
  rw [← add_div,← hi]
  exact div_le_div_of_nonneg_right (h₃ i) hi'

end ArithmeticDerivative.Collision.Ordinary.Scale
