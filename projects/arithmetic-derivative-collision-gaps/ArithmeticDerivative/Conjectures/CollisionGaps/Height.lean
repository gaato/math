module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Minimum
public import ArithmeticDerivative.Questions.Addition.PairBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rate bound from the common value of a collision

For M = lcm(a,b), every prime power in M loses at most one copy of
its prime in the common derivative. Write M as one input times the
odd part of the other input left after removing the gcd. Repeated
primes then cost at least log 4 and log 27, respectively, per unit
of logarithmic derivative. No bound on the difference is assumed.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real UniqueFactorizationMonoid

variable {a b k : ℕ}

private theorem dvd_scaled_output {x m : ℕ} (hm : 0 < m) (hx : x ∣ m) :
    x ∣ radical m * D x := by
  have hd := (Nat.div_dvd_iff_dvd_mul radical_dvd_self (Nat.radical_pos x)).mp
    (div_radical_dvd_D x)
  exact hd.trans (Nat.mul_dvd_mul_right (radical_dvd_radical hx hm.ne') _)

/-- One copy of each prime may disappear, even when the inputs are not coprime. -/
theorem lcm_div_radical_dvd (ha : 0 < a) (hb : 0 < b) (he : D a = D b) :
    a.lcm b / radical (a.lcm b) ∣ D b := by
  have h := Nat.lcm_pos ha hb
  rw [Nat.div_dvd_iff_dvd_mul radical_dvd_self (Nat.radical_pos _)]
  exact Nat.lcm_dvd (he ▸ dvd_scaled_output h (Nat.dvd_lcm_left a b))
    (dvd_scaled_output h (Nat.dvd_lcm_right a b))

theorem excess_lcm_le (ha : 0 < a) (hb : 1 < b) (he : D a = D b) :
    Height.excess (a.lcm b) ≤ log (D b) := by
  have hy := D_pos hb
  have hm := Nat.lcm_pos ha (show 0 < b by omega)
  have hr := Nat.radical_pos (a.lcm b)
  have hd := (Nat.div_dvd_iff_dvd_mul radical_dvd_self hr).mp
    (lcm_div_radical_dvd ha (by omega) he)
  have hl := log_le_log (Nat.cast_pos.mpr hm)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hr hy) hd))
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hl
  unfold Height.excess
  linarith only [hl]

theorem log108 : log 108 = 2 * log 2 + 3 * log 3 := by
  rw [show (108 : ℝ) = 2^2 * 3^3 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, log_pow]
  norm_num

private theorem cost {u p : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hp : p = 2 ∨ p = 3) (h : ∀ q ∈ u.primeFactors, p ≤ q) :
    p * log p * slope rule u ≤ Height.excess u + 6 * (k + 2 * log u / k) := by
  simp only [slope, rule, Int.cast_natCast]
  exact Height.slope_cost hu hk hp h

/-- Charge the full first input and the reduced second input to their lcm. -/
private theorem odd_cost (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (ho : ¬ 2 ∣ b / a.gcd b) :
    2 * log 2 * slope rule a + 3 * log 3 * (slope rule b - slope rule (a.gcd b)) ≤
      Height.excess (a.lcm b) + 6 * (k + 2 * log a / k) + 6 * (k + 2 * log b / k) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hd := Nat.gcd_dvd_right a b
  have ht := Nat.div_pos (Nat.le_of_dvd hb hd) hg
  have he : a * (b / a.gcd b) = a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' hd]
  have hs := ordinary_rule.slope_mul hg ht
  rw [Nat.mul_div_cancel' hd] at hs
  have h₁ := cost ha hk (.inl rfl) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  have h₂ := cost ht hk (.inr rfl) (fun q h => by
    have := (Nat.prime_of_mem_primeFactors h).two_le
    have hn : q ≠ 2 := by
      rintro rfl
      exact ho (Nat.dvd_of_mem_primeFactors h)
    omega)
  have hl := Height.excess_add_le ha ht
  rw [he] at hl
  have hm := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr (Nat.div_le_self b (a.gcd b))))
    (Nat.cast_nonneg (α := ℝ) k)
  push_cast at h₁ h₂
  simp only [div_eq_mul_inv] at h₁ h₂ hm ⊢
  linarith only [h₁, h₂, hl, hm, congrArg (fun u => 3 * log 3 * u) hs]

/-- A bound for every pair, in terms of the slope of the gcd.
The cutoff k can be chosen after the pair is known. -/
theorem collision_cost (ha : 1 < a) (hab : a < b) (he : D a = D b) (hk : 0 < k) :
    log 108 * slope rule b ≤ log (D b) + 3 * log 3 * slope rule (a.gcd b)
      + 12 * (k + 2 * log b / k) := by
  have ha' : 0 < a := by omega
  have hb : 0 < b := by omega
  have hg := Nat.gcd_pos_of_pos_left b ha'
  have hlcm := excess_lcm_le ha' (by omega) he
  have hm := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ha') (Nat.cast_le.mpr hab.le))
    (Nat.cast_nonneg (α := ℝ) k)
  have hs : slope rule b ≤ slope rule a := by
    simp only [slope, rule, Int.cast_natCast, he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hab.le)
  rw [log108]
  by_cases ho : 2 ∣ b / a.gcd b
  · have hn : ¬ 2 ∣ a / b.gcd a := by
      rw [Nat.gcd_comm]
      intro h
      have hd := Nat.dvd_gcd h ho
      rw [Nat.coprime_div_gcd_div_gcd hg] at hd
      omega
    have hx := odd_cost hb ha' hk hn
    rw [Nat.gcd_comm b a, Nat.lcm_comm b a] at hx
    have ht := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 3 * log 3 by have := log_pos (by norm_num : (1:ℝ) < 3); positivity)
    simp only [div_eq_mul_inv] at hm hx ⊢
    linarith only [hlcm, hm, hx, ht]
  · have hx := odd_cost ha' hb hk ho
    have ht := mul_le_mul_of_nonneg_left hs (zero_le_one.trans one_le_two_log_two)
    simp only [div_eq_mul_inv] at hm hx ⊢
    linarith only [hlcm, hm, hx, ht]

private theorem log_output (hb : 1 < b) (hk : 0 < k) :
    log (D b) ≤ log b + k + log b / k := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hy : (0 : ℝ) < D b := Nat.cast_pos.mpr (D_pos hb)
  have hs : (D b : ℝ) / b ≤ log b := by
    rw [div_le_iff₀ hb', mul_comm]
    exact (le_mul_of_one_le_left hy.le one_le_two_log_two).trans (derivative_log_two b)
  have ht := (log_le_self (show (0:ℝ) ≤ D b / (b:ℝ) / k by positivity)).trans
    (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _))
  rw [log_div (by positivity) (by positivity), log_div hy.ne' hb'.ne'] at ht
  linarith only [ht, log_le_self (Nat.cast_nonneg k)]

/-- Any positive upper bound u for the gcd can replace it here.
In particular one may take u = b - a. -/
theorem rate_gap_bound {u : ℕ} (ha : 1 < a) (hab : a < b) (he : D a = D b)
    (hu : a.gcd b ≤ u) (hk : 0 < k) :
    log 108 * rate rule b ≤ 1 + 3 * log 3 * topRate * (log u / log b)
      + 13 * k / log b + 25 / k := by
  have hb : 1 < b := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_left b (show 0 < a by omega)
  have hb' := log_pos (show (1:ℝ) < b by exact_mod_cast hb)
  have hs := (slope_le_log hg).trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr hu)) topRate_pos.le)
  have h₃ := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 3 * log 3 by have := log_pos (by norm_num : (1:ℝ) < 3); positivity)
  have hx := collision_cost ha hab he hk
  have ht := log_output hb hk
  apply (mul_le_mul_iff_left₀ hb').mp
  rw [mul_assoc, rate_mul_log rule hb, add_mul, add_mul, add_mul, one_mul,
    mul_assoc (3 * log 3 * topRate), div_mul_cancel₀ _ hb'.ne', div_mul_cancel₀ _ hb'.ne']
  simp only [div_eq_mul_inv] at hx ht ⊢
  linarith only [hx, ht, h₃]

end ArithmeticDerivative.Collision.Ordinary
