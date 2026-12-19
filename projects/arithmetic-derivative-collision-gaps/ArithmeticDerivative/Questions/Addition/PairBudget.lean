module

public import ArithmeticDerivative.Questions.Addition.Excess
public import NumberTheory.RadicalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two simultaneous logarithmic derivatives at coprime inputs

At most one input is even. This gives two different prime costs.
The optional height theorem bounds the sum of the two excesses by
applying the radical estimate to x + (y-x) = y.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Height

open Real Filter UniqueFactorizationMonoid

variable {x y k : ℕ} {η : ℝ} {H : ℝ → ℝ}

theorem slope_cost {u p : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hp : p = 2 ∨ p = 3) (h : ∀ q ∈ u.primeFactors, p ≤ q) :
    p * log p * ((D u:ℝ) / u) ≤ Height.excess u + 6 * (k + 2 * log u / k) := by
  refine Height.slope_le hu hk ?_ ?_
  · rcases hp with rfl | rfl
    · push_cast
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    · push_cast
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  intro q hq
  have h₁ : (p : ℝ) ≤ q := by exact_mod_cast h q hq
  have hp' : 0 < p := by omega
  exact mul_le_mul h₁ (log_le_log (by positivity) h₁) (log_natCast_nonneg _) (by positivity)

theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num

theorem log_twenty_seven : log 27 = 3 * log 3 := by
  rw [show (27:ℝ) = 3^3 by norm_num,log_pow]; norm_num

private theorem odd_cost (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (ho : ¬ 2 ∣ y) :
    log 4 * ((D x:ℝ) / x) + log 27 * ((D y:ℝ) / y) ≤
      excess x + excess y + 6 * (k + 2 * log x / k) + 6 * (k + 2 * log y / k) := by
  have h₁ := slope_cost hx hk (.inl rfl) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  have h₂ := slope_cost hy hk (.inr rfl) (fun q h => by
    have := (Nat.prime_of_mem_primeFactors h).two_le
    have hn : q ≠ 2 := fun he => ho (he ▸ Nat.dvd_of_mem_primeFactors h)
    omega)
  push_cast at h₁ h₂
  rw [log_four,log_twenty_seven]
  linarith only [h₁,h₂]

theorem two_cost (hx : 0 < x) (hy : x < y) (hc : x.Coprime y)
    (hd : (D y:ℝ) / y ≤ (D x:ℝ) / x) (hk : 0 < k) :
    log 4 * ((D x:ℝ) / x) + log 27 * ((D y:ℝ) / y) ≤
      excess x + excess y + 12 * (k + 2 * log y / k) := by
  have hm := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hy.le))
    (Nat.cast_nonneg (α := ℝ) k)
  by_cases ho : 2 ∣ y
  · have hn : ¬ 2 ∣ x := fun h => Nat.prime_two.not_dvd_one
      ((Nat.dvd_gcd h ho).trans hc.gcd_eq_one.dvd)
    have h := odd_cost (hx.trans hy) hx hk hn
    have hu := mul_nonneg (sub_nonneg.mpr
      (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 27)))
      (sub_nonneg.mpr hd)
    simp only [div_eq_mul_inv] at h hm hu ⊢
    linarith only [h,hm,hu]
  · have h := odd_cost hx (hx.trans hy) hk ho
    simp only [div_eq_mul_inv] at h hm ⊢
    linarith only [h,hm]

private theorem excess_pair (hr : NumberTheory.RadicalBound H)
    (hη : 0 < η) (hη' : η < 1/2) (hx : 0 < x) (hy : x < y) (hc : x.Coprime y)
    (hh : H η ≤ log y) :
    excess x + excess y ≤ (1+η)*log y + log ↑(y-x : ℕ) := by
  have ht := Nat.sub_pos_of_lt hy
  have he := Nat.sub_add_cancel hy.le
  have hb := hr hη hη' ht hx ((Nat.coprime_sub_self_left hy.le).mpr hc.symm) (by rwa [he])
  rw [he] at hb
  have hxy := hx.trans hy
  have hl := excess_add_le (Nat.mul_pos ht hx) hxy
  have hl' := excess_add_le ht hx
  have hu : 0 ≤ excess (y-x) := sub_nonneg.mpr (log_le_log
    (Nat.cast_pos.mpr (Nat.radical_pos _)) (Nat.cast_le.mpr (Nat.le_of_dvd ht radical_dvd_self)))
  have hm := log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hy.le)
  unfold excess at hl hl' hu ⊢
  simp only [Nat.cast_mul,log_mul (by positivity : (↑(y-x : ℕ) : ℝ) ≠ 0)
    (by positivity : (x:ℝ) ≠ 0)] at hl hl'
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hl
  linarith only [hl,hl',hu,hb,hm]

/-- A two-point estimate. The root library isolates this precise input
so that its corollaries do not depend on a particular height theory. -/
def PairBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, 0 < x → x < y → x.Coprime y →
    (D y:ℝ) / y ≤ (D x:ℝ) / x →
    log 4 * ((D x:ℝ) / x) + log 27 * ((D y:ℝ) / y) ≤
      (1+ε) * log y + log ↑(y-x : ℕ)

theorem pairBudget_of_radical (hr : NumberTheory.RadicalBound H) : PairBudget := by
  intro ε he
  let η := min (ε/3) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η < 1/2 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (24/η)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hu : 24/(k:ℝ) < η := (div_lt_iff₀ hk').mpr
    (by linarith only [(div_lt_iff₀ hη).mp hk])
  have ht : Tendsto (fun y : ℕ => log y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (H η)),
    (ht.const_mul_atTop hη).eventually (eventually_ge_atTop (12*(k:ℝ)))] with y hh hb
  intro x hx hy hc hd
  have hl := log_natCast_nonneg y
  have h₁ := two_cost hx hy hc hd (by exact_mod_cast hk' : 0 < k)
  have h₂ := excess_pair hr hη hη' hx hy hc hh
  have h₃ := mul_le_mul_of_nonneg_right hu.le hl
  have h₄ := mul_le_mul_of_nonneg_right (show η ≤ ε/3 from min_le_left ..) hl
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄,hb]

end ArithmeticDerivative.Height
