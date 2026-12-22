module

public import ArithmeticDerivative.Concentration.Inverse.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical coefficient with a prescribed divisor of the gap

Even one upper-endpoint witness at tolerance H/n has the smallest
possible gap. Odd prime divisors are impossible. Each fixed power
of two is eventually harmless for coverage of the entire interval.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Filter Real

variable {m n c K : ℕ}

private theorem power_of_log {j : ℕ} (hc : 0 < c)
    (h : log c = j * log 4) : c = 4^j := by
  have hh := log_injOn_pos (show (c:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast hc)
    (show (↑(4^j:ℕ):ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast (by positivity : 0 < (4:ℕ)^j))
    (h.trans (log_four_pow j).symm)
  exact_mod_cast hh

private theorem power_of_dvd_four {j : ℕ} (hd : m ∣ 4^j) : ∃ r : ℕ, m = 2^r := by
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul] at hd
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨r,hr⟩

theorem penalty_eq_zero (hm : 0 < m) : logPenalty m = 0 ↔ ∃ r : ℕ, m = 2^r := by
  constructor
  · intro h
    apply power_of_dvd_four (j := required m)
    rw [← power_of_log (stableMod_pos m) (sub_eq_zero.mp h)]
    exact dvd_stableMod hm.ne'
  rintro ⟨r,hr⟩
  have ht : m ∣ 4^r := by
    rw [hr,show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  have hh : 4^r ∣ D (4^r) := ⟨r,(integral_iff (by positivity)).mp (slope_four r)⟩
  obtain ⟨k,hk⟩ := power_of_dvd_four ((stableMod_dvd_iff hm.ne' hh).mpr ht)
  rw [logPenalty,← slope_stable hm,hk,two_power_slope]
  linarith only [congrArg (fun z => z * log ↑(2^k:ℕ)) topRate_log]

/-- Every top witness at the threshold uses only the prime two. -/
theorem critical_gap (g : RateHit rule m K topRate (topRate/n) n c) :
    ∃ d : ℕ, decline n = d ∧ c = 4^d := by
  have hn : 1 < n := by have := g.index; omega
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  obtain ⟨_,hc,_,hs,_,h,_⟩ := (hit_iff hn).mp g
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le
    (decline_nonneg.mp ((slope_nonneg c).trans_eq hs))
  have he : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  refine ⟨d,he,power_of_log hc ?_⟩
  rcases first_jump hc (hs.trans he) with heq|hj
  · exact heq
  rw [← he] at hj
  let z := log 27 - log 4
  have hz : 1 ≤ z := by
    have ht := log_le_sub_one_of_pos (show (0:ℝ) < (4:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    unfold z
    linarith only [ht,log27_bound]
  have ht := topRate_pos
  have hle : topRate/n ≤ topRate := div_le_self ht.le hn'.le
  have hh := (passes_iff (by omega : 0 < n) ht z).mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left hj _) (sub_nonneg.mpr hle)) h)
  rw [passes,div_self ht.ne',one_mul] at hh
  have hlog := log_le_sub_one_of_pos (by positivity : (0:ℝ)<n)
  have hz' : log n ≤ (n-1:ℝ)*z := hlog.trans (le_mul_of_one_le_right
    (sub_nonneg.mpr hn'.le) hz)
  have hu : (n:ℝ)*log n ≤ (n-1:ℝ)*(log ↑(n+1) + z) := by
    linarith only [hz',mul_le_mul_of_nonneg_left (log_pair (by omega : 0 < n))
      (sub_nonneg.mpr hn'.le)]
  exfalso
  linarith only [hh,mul_le_mul_of_nonneg_left hu ht.le,slope_nonneg (n+1),
    mul_le_mul_of_nonneg_left (slope_le_log (by omega : 0 < n)) (zero_le_one.trans hn'.le)]

theorem Covers.critical_modulus (h : Covers m K (topRate/n) n) : ∃ r : ℕ, m = 2^r := by
  obtain ⟨c,g⟩ := h topRate ⟨topRate_pos.le,le_rfl⟩
  obtain ⟨d,_,rfl⟩ := critical_gap g
  exact power_of_dvd_four g.multiple

theorem critical_eventually (m K : ℕ) :
    ∀ᶠ n : ℕ in atTop, Covers m K (topRate/n) n ↔
      (∃ r : ℕ, m = 2^r) ∧ ∃ j : ℕ, n = 2^j := by
  by_cases hm : ∃ r : ℕ, m = 2^r
  · have hm' : 0 < m := by obtain ⟨r,rfl⟩ := hm; positivity
    filter_upwards [inverse_criterion hm' K topRate_pos,inverse_criterion one_pos K topRate_pos,
      eventually_gt_atTop (K+1),eventually_gt_atTop 8] with n h₁ h₂ hK hn
    rw [(penalty_eq_zero hm').mpr hm] at h₁
    rw [(penalty_eq_zero one_pos).mpr ⟨0,rfl⟩] at h₂
    rw [h₁,← h₂,inverse_iff]
    refine ⟨fun h => ⟨hm,?_⟩,?_⟩
    · obtain ⟨k,_,h⟩ := h.2.resolve_left (by omega)
      exact ⟨k,h⟩
    rintro ⟨_,k,rfl⟩
    refine ⟨hK,Or.inr ⟨k,?_,rfl⟩⟩
    by_contra! hk
    exact hn.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega))
  filter_upwards with n
  exact ⟨fun h => False.elim (hm h.critical_modulus),fun h => False.elim (hm h.1)⟩

end ArithmeticDerivative.Collision.Ordinary
