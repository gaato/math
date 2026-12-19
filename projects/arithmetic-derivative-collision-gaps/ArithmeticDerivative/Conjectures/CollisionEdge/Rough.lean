module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Definitions
public import NumberTheory.ConsecutivePowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negligible residual rates and rounding exponents
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology NumberTheory.ConsecutivePowers

variable {t : ℕ → ℝ} {v n : ℕ → ℕ} {α : ℝ}

/-- Choose a real scale that absorbs the cost of each extra modulus. -/
theorem choose_scale (C : ℕ → ℕ) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun i => log (C i) / t i) atTop (𝓝 0) := by
  let t (i : ℕ) := ((i:ℝ)+1)*(1+log (C i))
  have ht (i : ℕ) : (i:ℝ) + 1 ≤ t i :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_natCast_nonneg _))
  have hu : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hp (i) : 0 < t i := lt_of_lt_of_le (by positivity) (ht i)
  refine ⟨t,hp,tendsto_atTop_mono ht hu,squeeze_zero
    (fun i => div_nonneg (log_natCast_nonneg _) (hp i).le) ?_ (hu.const_div_atTop 1)⟩
  intro i
  rw [div_le_div_iff₀ (hp i) (by positivity)]
  unfold t
  linarith only [Nat.cast_nonneg (α := ℝ) i]

theorem floor_ratio (ht : Tendsto t atTop atTop) (ha : 0 ≤ α) :
    Tendsto (fun i => (⌊α * t i⌋₊ : ℝ) / t i) atTop (𝓝 α) := by
  have hl := (ht.const_div_atTop 1).const_sub α
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_le_iff₀ hi).mpr (Nat.floor_le (mul_nonneg ha hi.le))

theorem succ_floor_ratio (ht : Tendsto t atTop atTop) (ha : 0 ≤ α) :
    Tendsto (fun i => (↑(⌊α * t i⌋₊+1) : ℝ) / t i) atTop (𝓝 α) := by
  have h := (floor_ratio ht ha).add (ht.const_div_atTop 1)
  rw [add_zero] at h
  exact h.congr (by intro i; rw [Nat.cast_succ,add_div])

/-- Prime factors of the cofactor go to infinity, so the cofactor
contributes o(t) to the slope. -/
theorem rough_slope (hp : ∀ i, 0 < t i)
    (hb : Tendsto (fun i => log (n i) / t i) atTop (𝓝 1))
    (hv : ∀ i, 0 < v i) (hs : ∀ i, v i ≤ n i)
    (h : ∀ i, Rough (i+2) (v i)) :
    Tendsto (fun i => slope rule (v i) / t i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => (↑(i+2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hd := ht.atTop_mul_atTop₀ (tendsto_log_atTop.comp ht)
  refine squeeze_zero (fun i => div_nonneg (slope_nonneg _) (hp i).le) ?_ (hb.div_atTop hd)
  intro i
  have hk : (1:ℝ) < ↑(i+2) := by exact_mod_cast (show 1 < i+2 by omega)
  have hl := log_pos hk
  have hu := slope_bound ordinary_rule (fun p h => by rw [D_prime h]; rfl)
    (by omega : 1 < i+2) (v i) (h i)
  have he := hu.trans (log_le_log (Nat.cast_pos.mpr (hv i)) (Nat.cast_le.mpr (hs i)))
  change slope rule (v i) / t i ≤ log (n i) / t i / (↑(i+2) * log ↑(i+2))
  rw [div_le_div_iff₀ (hp i) (by positivity),div_mul_cancel₀ _ (hp i).ne',mul_comm]
  exact he

end ArithmeticDerivative.Collision.Ordinary.Edge
