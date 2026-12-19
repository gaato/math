module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Neighbors
public import ArithmeticDerivative.Conjectures.CollisionEdge.LogScale
import ArithmeticDerivative.Conjectures.CollisionIndices.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjusting the common deficit without changing the drop

After incorporating a fixed divisor via m^m, spend the remaining
slope on copies of 4 and 27. Switching one copy of 4 to 27 adds
topRate * log 27 - 1 to the deficit at both inputs.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {n : ℕ → ℕ} {α β δ t : ℝ}

theorem succ_ratio (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => (↑(n i+1):ℝ) / n i) atTop (𝓝 1) ∧
    Tendsto (fun i => log ↑(n i+1) / log (n i)) atTop (𝓝 1) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have h := (ht.const_div_atTop 1).const_add 1
  rw [add_zero] at h
  have hr : Tendsto (fun i => (↑(n i+1):ℝ) / n i) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [Nat.cast_succ,add_div,div_self (by positivity)]
    rfl
  have hl := ((hr.log one_ne_zero).div_atTop (log_top hn)).const_add 1
  rw [add_zero] at hl
  refine ⟨hr,hl.congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
  have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hi)
  rw [log_div (by positivity) (by positivity)]
  field_simp
  ring

theorem drop_scale (hn : Tendsto n atTop atTop)
    (ha : Tendsto (fun i => rate rule (n i)) atTop (𝓝 α))
    (hb : Tendsto (fun i => rate rule (n i+1)) atTop (𝓝 β)) :
    Tendsto (fun i => decline (n i) / ((n i:ℝ)*log (n i))) atTop (𝓝 (α-β)) := by
  obtain ⟨h₁,h₂⟩ := succ_ratio hn
  have h := ha.sub ((hb.mul h₁).mul h₂)
  rw [mul_one,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
  have h₃ := log_pos (show (1:ℝ) < n i by exact_mod_cast hi)
  have h₄ := log_pos (show (1:ℝ) < ↑(n i+1) by exact_mod_cast (show 1 < n i+1 by omega))
  simp only [rate,rule,Int.cast_natCast,decline]
  field_simp

private theorem multiplier_deficit {m : ℕ} (hm : 0 < m) (j k : ℕ) :
    deficit (m^m * 27^j * 4^k) = deficit (m^m) + j * (topRate * log 27 - 1) := by
  rw [additive (by positivity) (by positivity),additive (by positivity) (by positivity)]
  unfold deficit
  rw [log_four_pow,slope_four,slope_27,log_27]
  linarith only [congrArg (· * (k:ℝ)) topRate_log]

/-- At positive limiting relative drop, an arbitrary fixed upward shift
of the two deficits can be prescribed. -/
theorem tune {m : ℕ} (hm : 0 < m) (ht : 0 ≤ t) (hn : Tendsto n atTop atTop)
    (hd : 0 < δ)
    (hs : Tendsto (fun i => decline (n i) / ((n i:ℝ)*log (n i))) atTop (𝓝 δ)) :
    ∃ c : ℕ → ℕ, (∀ i, 0 < c i) ∧ (∀ i, m ∣ c i) ∧
      (∀ᶠ i in atTop, slope rule (c i) = decline (n i)) ∧
      Tendsto (fun i => deficit (c i) / log (n i)) atTop (𝓝 t) := by
  let w := topRate * log 27 - 1
  have hw : 0 < w := sub_pos.mpr (by rw [mul_comm]; exact one_lt_cost)
  let j (i : ℕ) := ⌊(t/w)*log (n i)⌋₊
  let k (i : ℕ) := D (n i) - D (n i+1) - (D m + j i)
  have hj : Tendsto (fun i => (j i:ℝ)/log (n i)) atTop (𝓝 (t/w)) :=
    floor_ratio (log_top hn) (div_nonneg ht hw.le)
  refine ⟨fun i => m^m * 27^(j i) * 4^(k i),fun _ => by positivity,
    fun _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hm.ne') _) _,?_,?_⟩
  · have hu := ((log_top hn).const_div_atTop (D m:ℝ)).add hj
    have hc := hu.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
    filter_upwards [hc.eventually_lt_const (half_pos hd),
      hs.eventually_const_lt (half_lt_self hd),
      hn.eventually (eventually_gt_atTop 1)] with i hi hi' hi₀
    have hl := log_pos (show (1:ℝ) < n i by exact_mod_cast hi₀)
    change ((D m:ℝ) / log (n i) + j i / log (n i)) / n i < δ/2 at hi
    rw [← add_div,div_div] at hi
    have hg : (D m:ℝ) + j i < decline (n i) := by
      have hf := hi.trans hi'
      rw [mul_comm (log (n i))] at hf
      exact (div_lt_div_iff_of_pos_right (by positivity)).mp hf
    rw [decline,lt_sub_iff_add_lt] at hg
    have hl' : D m + j i + D (n i+1) < D (n i) := by exact_mod_cast hg
    rw [ordinary_rule.slope_mul (by positivity) (by positivity),
      ordinary_rule.slope_mul (by positivity) (by positivity),slope_self hm,slope_27,slope_four,
      ← Nat.cast_add,← Nat.cast_add,decline]
    have he : D m + j i + k i = D (n i) - D (n i+1) := by unfold k; omega
    rw [he, Nat.cast_sub (by omega)]
  · have hv := ((log_top hn).const_div_atTop (deficit (m^m))).add (hj.mul_const w)
    rw [zero_add,div_mul_cancel₀ _ hw.ne'] at hv
    refine hv.congr fun i => ?_
    rw [multiplier_deficit hm,add_div]
    unfold w
    ring

end ArithmeticDerivative.Collision.Ordinary.Edge
