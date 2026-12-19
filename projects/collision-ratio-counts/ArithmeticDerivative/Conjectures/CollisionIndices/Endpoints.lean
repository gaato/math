module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the endpoints with a prescribed modulus

For fixed m and all sufficiently large n, it suffices to hit 0 and
H. The assertion is uniform in the tolerance, the bound on the common
value and the log budget. The index threshold is explicit.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {n c d m K : ℕ} {ε r b : ℝ}

private theorem relative_step (hc : 0 < c) (hd : 0 < d) (hs : slope rule c = d) :
    ∃ a : ℕ, c < a ∧ slope rule a = d ∧ 7*d * (log a - log c) ≤ 16 * log c := by
  obtain ⟨a,ha,hs',h⟩ := next_gap hc hd hs
  refine ⟨a,ha,hs',?_⟩
  rcases h with h|h
  · have hl : d * log 4 ≤ log c := by
      apply (mul_le_mul_iff_right₀ topRate_pos).mp
      rw [mul_left_comm,topRate_log,mul_one,← hs]
      exact slope_le_log hc
    have hw : log 27 ≤ 3 * log 4 := by
      rw [← show log ((4:ℝ)^3) = 3*log 4 by rw [log_pow,Nat.cast_ofNat]]
      exact log_le_log (by norm_num) (by norm_num)
    rw [h]
    linarith only [hl,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) d),
      log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ c)]
  exact h.2

theorem multiple_step (hm : 0 < m) (hc : 0 < c) (hmc : m ∣ c)
    (hs : slope rule c = d) (hd : required m < d) :
    ∃ a : ℕ, c < a ∧ m ∣ a ∧ slope rule a = d ∧
      7*(d-(required m:ℝ)) * (log a - log c) ≤ 16 * log c := by
  obtain ⟨_,j,hj,rfl,hsj⟩ := (multiple_iff hm hc).mp ⟨hmc,hs⟩
  obtain ⟨k,hjk,hsk,hstep⟩ := relative_step hj (by omega : 0 < d-required m) hsj
  have hw := stableMod_pos m
  have hk := hj.trans hjk
  obtain ⟨hma,hsa⟩ := (multiple_iff hm (Nat.mul_pos hw hk)).mpr ⟨hd.le,k,hk,rfl,hsk⟩
  refine ⟨_,Nat.mul_lt_mul_of_pos_left hjk hw,hma,hsa,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  rw [Nat.cast_sub hd.le] at hstep
  linarith only [hstep,log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ stableMod m)]

/-- If there is a free factor, s = d - required m is the number of
free slope units. The condition below is s log(n+1) ≥ 4d log 4. -/
theorem endpoints_of_room (hm : 0 < m)
    (hroom : (required m:ℝ) < decline n →
      4 * decline n * log 4 ≤ (decline n - required m) * log ↑(n+1)) :
    CoversWithin m K ε b n ↔
      (∃ c : ℕ, RateHit rule m K 0 ε n c ∧ log c ≤ b) ∧
      (∃ c : ℕ, RateHit rule m K topRate ε n c ∧ log c ≤ b) := by
  constructor
  · exact fun h => ⟨h 0 ⟨le_rfl,topRate_pos.le⟩,h topRate ⟨topRate_pos.le,le_rfl⟩⟩
  rintro ⟨⟨a,ga,ha⟩,⟨c,gc,hc⟩⟩
  apply sweep ga ha gc hc
  intro r hr hr' j hj hmj hs hl
  have hn : 1 < n := by have := gc.index; omega
  have hd := (slope_nonneg j).trans_eq hs
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hd)
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hmd := ((multiple_iff hm hj).mp ⟨hmj,hs.trans hde⟩).1
  have he := (abs_nonneg _).trans_lt gc.right
  have hfree : required m < d := by
    apply lt_of_le_of_ne hmd
    rintro h
    have hj' := unique_multiple hm hj hmj (hs.trans (hde.trans (by rw [h])))
    obtain ⟨_,ha',hma,hsa,_,_,h₀⟩ := (hit_iff hn).mp ga
    have ha'' := unique_multiple hm ha' hma (hsa.trans (hde.trans (by rw [h])))
    rw [← hj'.trans ha''.symm,zero_add] at h₀
    linarith only [h₀,hl,mul_pos (he.trans_le hr) (log_pair_pos hj hn)]
  obtain ⟨k,hjk,hmk,hs',hstep⟩ := multiple_step hm hj hmj (hs.trans hde) hfree
  rw [← hde] at hstep
  refine ⟨k,hjk,hmk,hs'.trans hde.symm,?_⟩
  have ht := topRate_pos
  have hf : (required m:ℝ) < decline n := by rw [hde]; exact_mod_cast hfree
  have hΔ := sub_nonneg.mpr hr
  have hH : r+ε ≤ topRate := by linarith only [hr']
  have h₁ : (r+ε) * (log j + log ↑(n+1)) ≤
      topRate * (decline n * log 4 + log ↑(n+1)) := by
    have h := mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr (log_pair (by omega : 0 < n)))
    linarith only [h,hl,slope_le_log (by omega : 0 < n),congrArg (fun z => decline n * z) topRate_log]
  let s := decline n - required m
  let Z := decline n * log 4 + log ↑(n+1)
  have hs₀ : 0 < s := sub_pos.mpr hf
  have hZ : Z ≤ log j + log ↑(n+1) := add_le_add_left (log_min hj hs) _
  have hv := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  have hcost : 16*topRate*Z ≤ (7*s+32)*ε*Z := by
    have hrm := mul_le_mul_of_nonneg_left (hroom hf) ht.le
    have hv' := mul_le_mul_of_nonneg_right (odd_cost gc).le (show 0 ≤ 7*s+32 by positivity)
    unfold Z s at *
    linarith only [hrm,hv',mul_nonneg ht.le hv]
  have h₂ : (r-ε) * (log k - log j) ≤ ε * Z := by
    apply (mul_le_mul_iff_right₀ hs₀).mp
    change (r+ε) * _ ≤ topRate * Z at h₁
    change 7*s * _ ≤ _ at hstep
    linarith only [mul_le_mul_of_nonneg_left hstep hΔ,hcost,h₁,
      mul_le_mul_of_nonneg_left hZ he.le,mul_nonneg hΔ hv]
  have hu : (topRate-ε)*Z < decline n + slope rule (n+1) := top_test gc
  change (r+ε) * _ ≤ topRate * Z at h₁
  linarith only [hu,h₁,h₂,mul_le_mul_of_nonneg_left hZ he.le]

/-- One explicit threshold, independent of all parameters except m. -/
theorem endpoints_explicit (hm : 0 < m)
    (hn : 4 * (1+(required m:ℝ)) * log 4 ≤ log ↑(n+1)) (K : ℕ) (ε b : ℝ) :
    CoversWithin m K ε b n ↔
      (∃ c : ℕ, RateHit rule m K 0 ε n c ∧ log c ≤ b) ∧
      (∃ c : ℕ, RateHit rule m K topRate ε n c ∧ log c ≤ b) := by
  apply endpoints_of_room hm
  intro h
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((Nat.cast_nonneg _).trans h.le))
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  rw [hde] at h ⊢
  have h₁ : required m+1 ≤ d := by exact_mod_cast (show required m < d by exact_mod_cast h)
  have h₂ : 1 ≤ (d:ℝ)-required m := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast h₁
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (required m)) log_four_pos.le
  linarith only [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right h₂ hp]

theorem endpoints_within (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (ε b : ℝ), CoversWithin m K ε b n ↔
      (∃ c : ℕ, RateHit rule m K 0 ε n c ∧ log c ≤ b) ∧
      (∃ c : ℕ, RateHit rule m K topRate ε n c ∧ log c ≤ b) := by
  have hv : Tendsto (fun n : ℕ => log ↑(n+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact (hv.eventually (eventually_ge_atTop _)).mono fun _ h => endpoints_explicit hm h

/-- The same endpoint test without a size budget. In fact one can
always use gaps no larger than the larger of the two witnesses. -/
theorem endpoints (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (ε : ℝ), Covers m K ε n ↔
      (∃ c : ℕ, RateHit rule m K 0 ε n c) ∧ (∃ c : ℕ, RateHit rule m K topRate ε n c) := by
  filter_upwards [endpoints_within hm] with n h K ε
  constructor
  · exact fun g => ⟨g 0 ⟨le_rfl,topRate_pos.le⟩,g topRate ⟨topRate_pos.le,le_rfl⟩⟩
  rintro ⟨⟨a,ga⟩,⟨c,gc⟩⟩
  exact ((h K ε (max (log a) (log c))).mpr
    ⟨⟨a,ga,le_max_left _ _⟩,⟨c,gc,le_max_right _ _⟩⟩).covers

end ArithmeticDerivative.Collision.Ordinary
