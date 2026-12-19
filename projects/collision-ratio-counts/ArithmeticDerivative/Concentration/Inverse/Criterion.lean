module

public import ArithmeticDerivative.Conjectures.CollisionIndices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single inequality for the inverse-index tolerance

Once the reduced index is large, the top test alone forces a drop
large enough to supply arbitrarily many free prime self-powers.
The fixed modulus shifts the log of the minimum gap by a constant.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {n m K c : ℕ} {a θ : ℝ}

/-- Extra log gap forced by divisibility by m. -/
def logPenalty (m : ℕ) := log (stableMod m) - required m * log 4

theorem penalty_nonneg (hm : 0 < m) : 0 ≤ logPenalty m := by
  apply sub_nonneg.mpr
  apply (mul_le_mul_iff_right₀ topRate_pos).mp
  rw [mul_left_comm, topRate_log, mul_one, ← slope_stable hm]
  exact slope_le_log (stableMod_pos m)

private theorem minimum_log {d : ℕ} (hd : required m ≤ d) (he : decline n = d) :
    log ↑(stableMod m * 4^(d-required m) : ℕ) = decline n * log 4 + logPenalty m := by
  have := stableMod_pos m
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity),log_four_pow,
    Nat.cast_sub hd,he,logPenalty]
  ring

theorem penalty_bound (hm : 0 < m) (hc : 0 < c) (hmc : m ∣ c) (hs : slope rule c = decline n) :
    decline n * log 4 + logPenalty m ≤ log c := by
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((slope_nonneg c).trans_eq hs))
  have he : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hd := ((multiple_iff hm hc).mp ⟨hmc,hs.trans he⟩).1
  have hl := minimum_multiple hm hd
  rw [← minimum_log hd he]
  exact log_le_log (by exact_mod_cast hl.1.1) (by exact_mod_cast hl.2 ⟨hc,hmc,hs.trans he⟩)

/-- With θ = H/a this is exactly the upper-endpoint inequality
for a gap of log size d log 4 + z. -/
def passes (θ z : ℝ) (n : ℕ) : Prop :=
  (θ*n - 1) * (topRate * (log ↑(n+1) + z) - slope rule (n+1)) <
    n * (slope rule n - slope rule (n+1))

theorem passes_iff (hn : 0 < n) (ha : 0 < a) (z : ℝ) :
    passes (topRate/a) z n ↔
    (topRate - a/n) * (decline n * log 4 + z + log ↑(n+1)) <
      decline n + slope rule (n+1) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [passes]
  field_simp
  have ht := topRate_pos
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ ht).mp
    linarith only [h,congrArg (fun v => v * (n*topRate-a) * decline n) topRate_log,
      congrArg (fun v => a * v) (slope_identity hn)]
  intro h
  linarith only [mul_lt_mul_of_pos_left h ht,
    congrArg (fun v => v * (n*topRate-a) * decline n) topRate_log,
    congrArg (fun v => a * v) (slope_identity hn)]

theorem Covers.passes (h : Covers m K (a/n) n) (hm : 0 < m) (ha : 0 < a) :
    Ordinary.passes (topRate/a) (logPenalty m) n := by
  obtain ⟨c,g⟩ := h topRate ⟨topRate_pos.le,le_rfl⟩
  have hn : 1 < n := by have := g.index; omega
  rw [passes_iff (by omega : 0 < n) ha]
  obtain ⟨_,hc,hmc,hs,hK,hu,_⟩ := (hit_iff hn).mp g
  rcases le_total (a/n) topRate with ht|ht
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add_left (penalty_bound hm hc hmc hs) _) (sub_nonneg.mpr ht)) hu
  have hd := (slope_nonneg c).trans_eq hs
  have hv := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (add_nonneg (add_nonneg (mul_nonneg hd log_four_pos.le)
      (penalty_nonneg hm)) hv)) ((Nat.cast_nonneg K).trans_lt hK)

private theorem strong_of_passes (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) (ht : 4 ≤ θ*n)
    (h : passes θ z n) : topRate * log ↑(n+1) < decline n := by
  have hv := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  have h₀ := mul_nonneg topRate_pos.le hz
  have hd : 0 ≤ topRate * (log ↑(n+1) + z) - slope rule (n+1) := by
    linarith only [h₀,slope_le_log (show 0 < n+1 by omega)]
  have h₁ : slope rule (n+1) ≤ slope rule n :=
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg (by linarith only [ht]) hd).trans (le_of_lt h))
      (by positivity : 0 < (n:ℝ))))
  have h₂ := odd_bound_of_le hn h₁
  unfold passes at h
  linarith only [h,h₀,h₂,mul_nonneg topRate_pos.le hv,slope_identity hn,
    mul_le_mul_of_nonneg_right ht hd]

/-- The coefficient may depend on n, provided the top test forces
enough room for the endpoint argument. -/
theorem inverse_uniform (hm : 0 < m) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 < a → 4 ≤ (topRate/a)*n →
      (Covers m K (a/n) n ↔ passes (topRate/a) (logPenalty m) n) := by
  have ht := topRate_pos
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [endpoints hm, eventually_gt_atTop (K+1),
    (hl.const_mul_atTop ht).eventually (eventually_ge_atTop ((K:ℝ)+required m))]
    with n he hn h₂ a ha h₁
  refine ⟨fun h => h.passes hm ha,fun h => ?_⟩
  have hn' : 0 < n := by omega
  have hd := strong_of_passes hn' (penalty_nonneg hm) h₁ h
  have hv : (K:ℝ)+required m < decline n := h₂.trans_lt
    ((mul_le_mul_of_nonneg_left (log_pair hn') ht.le).trans_lt hd)
  have ht₁ : (required m:ℝ) < decline n := (le_add_of_nonneg_left (Nat.cast_nonneg K)).trans_lt hv
  have hk := ((le_add_of_nonneg_right (Nat.cast_nonneg (required m))).trans_lt hv).trans_le
    (le_add_of_nonneg_right (slope_nonneg (n+1)))
  refine (he _ _).mpr ⟨zero_of_free hm hn (by positivity) hk ht₁,?_⟩
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((Nat.cast_nonneg _).trans ht₁.le))
  have heq : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hmd : required m ≤ d := by rw [heq] at ht₁; exact_mod_cast ht₁.le
  obtain ⟨hc,hmc,hs⟩ := (minimum_multiple hm hmd).1
  refine ⟨_, hit_top hn hc hmc (hs.trans heq.symm) hk (by positivity) ?_⟩
  rw [minimum_log hmd heq]
  exact (passes_iff hn' ha _).mp h

/-- At any fixed inverse-index tolerance, all side conditions eventually
follow from the single inequality. The modulus contributes only logPenalty. -/
theorem inverse_criterion (hm : 0 < m) (K : ℕ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Covers m K (a/n) n ↔ passes (topRate/a) (logPenalty m) n := by
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [inverse_uniform hm K,
    (hu.const_mul_atTop (div_pos topRate_pos ha)).eventually (eventually_ge_atTop 4)] with n hn ht
  exact hn a ha ht

/-- For any modulus even the upper endpoint needs a large left slope. -/
theorem Covers.inverse_slope (h : Covers m K (a/n) n) (ha : topRate ≤ a) :
    (topRate/a) * log n ≤ log 4 * slope rule n + 1 := by
  obtain ⟨c,g⟩ := h topRate ⟨topRate_pos.le,le_rfl⟩
  have hn : 0 < n := by have := g.index; omega
  have ht := topRate_pos
  have ha' := ht.trans_le ha
  have hh := (passes_iff hn ha' 0).mpr (by simpa using top_test g)
  have h₀ : topRate/a ≤ 1 := (div_le_one ha').mpr ha
  have hv : log ↑(n+1) ≤ (n:ℝ) := by
    simpa using log_le_sub_one_of_pos (by positivity : (0:ℝ) < ↑(n+1))
  have hz : (topRate/a)*n*(topRate*log ↑(n+1)) ≤ n * slope rule n + topRate*n := by
    rw [Ordinary.passes,add_zero] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hv ht.le,slope_nonneg (n+1),
      mul_le_mul_of_nonneg_right h₀ (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (slope_nonneg (n+1)))]
  apply (mul_le_mul_iff_right₀ (mul_pos ht (by positivity : 0 < (n:ℝ)))).mp
  linarith only [hz,congrArg (fun z => z * n * slope rule n) topRate_log,
    mul_le_mul_of_nonneg_left (log_pair hn)
      (show 0 ≤ topRate*n*(topRate/a) by positivity)]

end ArithmeticDerivative.Collision.Ordinary
