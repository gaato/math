module

public import ArithmeticDerivative.Conjectures.Collisions.Slopes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interval of normalized rates

The prime values define the endpoints, even if unbounded. Products of two
prime powers approximate every point between them by rounding one exponent.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {x y : ℕ} {r : ℝ}

/-- Natural logarithm. The theorems use this only at integers greater than one. -/
noncomputable def rate (d : ℕ → ℤ) (a : ℕ) : ℝ :=
  (d a : ℝ) / a / Real.log a

/-- The closed interval spanned by the rates at primes. The defining inequalities
also work when one or both endpoints are infinite. -/
def spectrum (d : ℕ → ℤ) : Set ℝ :=
  {r | (∀ a : ℝ, (∀ p : ℕ, p.Prime → a ≤ rate d p) → a ≤ r) ∧
       (∀ b : ℝ, (∀ p : ℕ, p.Prime → rate d p ≤ b) → r ≤ b)}

noncomputable def slope (d : ℕ → ℤ) (n : ℕ) : ℝ := (d n : ℝ) / n

theorem LeibnizZ.slope_mul (h : LeibnizZ d) (hx : 0 < x) (hy : 0 < y) :
    slope d (x*y) = slope d x + slope d y := by
  unfold slope
  rw [h]
  push_cast
  field_simp

theorem LeibnizZ.slope_pow (h : LeibnizZ d) (hx : 0 < x) (j : ℕ) :
    slope d (x^j) = j * slope d x := by
  induction j with
  | zero => simp [slope, h.one]
  | succ j ih =>
    rw [pow_succ, h.slope_mul (by positivity) hx, ih, Nat.cast_succ]
    ring

theorem rate_mul_log (d : ℕ → ℤ) (hx : 1 < x) :
    rate d x * Real.log x = slope d x := by
  exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hx)).ne'

theorem LeibnizZ.rate_mem (h : LeibnizZ d) (hx : 1 < x) : rate d x ∈ spectrum d := by
  induction x using Nat.strong_induction_on
  next n ih =>
    by_cases hn : n.Prime
    · exact ⟨fun _ hb => hb n hn, fun _ hb => hb n hn⟩
    obtain ⟨a, b, ha, hb, he⟩ := (Nat.not_prime_iff_exists_mul_eq hx).mp hn
    have ha' : 1 < a := by
      by_contra! h₀
      rcases (show a = 0 ∨ a = 1 by omega) with h₁ | h₁ <;> simp [h₁] at he <;> omega
    have hb' : 1 < b := by
      by_contra! h₀
      rcases (show b = 0 ∨ b = 1 by omega) with h₁ | h₁ <;> simp [h₁] at he <;> omega
    have ia := ih a ha ha'
    have ib := ih b hb hb'
    have hla := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast ha')
    have hlb := Real.log_pos (show (1 : ℝ) < b by exact_mod_cast hb')
    have hln := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hx)
    change slope d n / Real.log n ∈ spectrum d
    have hl : Real.log n = Real.log a + Real.log b := by
      rw [← he, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hd : slope d n = rate d a * Real.log a + rate d b * Real.log b := by
      rw [← he, h.slope_mul (by omega) (by omega), rate_mul_log d ha', rate_mul_log d hb']
    constructor
    · intro c hc
      rw [le_div_iff₀ hln, hl, hd, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (ia.1 c hc) hla.le)
        (mul_le_mul_of_nonneg_right (ib.1 c hc) hlb.le)
    · intro c hc
      rw [div_le_iff₀ hln, hl, hd, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (ia.2 c hc) hla.le)
        (mul_le_mul_of_nonneg_right (ib.2 c hc) hlb.le)

theorem spectrum_closed (d : ℕ → ℤ) : IsClosed (spectrum d) := by
  have he : spectrum d =
      (⋂ a : {a : ℝ // ∀ p : ℕ, p.Prime → a ≤ rate d p}, Set.Ici a.val) ∩
      (⋂ b : {b : ℝ // ∀ p : ℕ, p.Prime → rate d p ≤ b}, Set.Iic b.val) := by
    ext z
    simp [spectrum]
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_Ici).inter (isClosed_iInter fun _ => isClosed_Iic)

/-- Round one exponent in x^k y^j. The unnormalised error stays bounded
by a single copy of the contribution of y. -/
private theorem interpolate (h : LeibnizZ d) (hx : 1 < x) (hy : 1 < y)
    (hxr : rate d x < r) (hry : r < rate d y) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 < n ∧ |rate d n - r| < ε := by
  have lx := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast hx)
  have ly := Real.log_pos (show (1 : ℝ) < y by exact_mod_cast hy)
  let A := r * Real.log x - slope d x
  let B := slope d y - r * Real.log y
  have ha : 0 < A := sub_pos.mpr ((div_lt_iff₀ lx).mp hxr)
  have hb : 0 < B := sub_pos.mpr ((lt_div_iff₀ ly).mp hry)
  -- For n = x^k * y^j the error times log n is j*B − k*A. Rounding j down
  -- leaves an error of magnitude less than B before division. Choose k first
  -- so even the lower bound k*log x for log n makes B / log n smaller than ε.
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (ε * Real.log x))
  have hk' : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  rw [div_lt_iff₀ (by positivity)] at hk
  let j := ⌊(k : ℝ) * A / B⌋₊
  have hj : (j : ℝ) * B ≤ k * A :=
    (le_div_iff₀ hb).mp (Nat.floor_le (by positivity))
  have hj' : (k : ℝ) * A < (j + 1 : ℝ) * B :=
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  let n := x ^ k * y ^ j
  have hn : 1 < n := (Nat.one_lt_pow hk'.ne' hx).trans_le
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hln := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hl : Real.log n = k * Real.log x + j * Real.log y := by
    unfold n
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  have he : B < ε * Real.log n := by
    rw [hl]
    linarith only [hk, mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ly.le)]
  have eqn : (rate d n - r) * Real.log n = (j : ℝ) * B - k * A := by
    rw [sub_mul, rate_mul_log d hn, hl]
    unfold n A B
    rw [h.slope_mul (by positivity) (by positivity), h.slope_pow (by omega), h.slope_pow (by omega)]
    ring
  refine ⟨n, hn, ?_⟩
  rw [← mul_lt_mul_iff_left₀ hln, ← abs_of_pos hln, ← abs_mul, eqn, abs_of_pos hln, abs_lt]
  constructor <;> linarith only [he, hj, hj', hb]

theorem LeibnizZ.approx_rate (h : LeibnizZ d) (hr : r ∈ spectrum d)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 1 < n ∧ |rate d n - r| < ε := by
  have below : ∃ p : ℕ, p.Prime ∧ rate d p < r + ε := by
    by_contra! hb
    linarith [hr.1 _ hb]
  have above : ∃ q : ℕ, q.Prime ∧ r - ε < rate d q := by
    by_contra! ha
    linarith [hr.2 _ ha]
  obtain ⟨p, hp, hp'⟩ := below
  obtain ⟨q, hq, hq'⟩ := above
  by_cases hl : rate d p < r
  · by_cases hu : r < rate d q
    · exact interpolate h hp.one_lt hq.one_lt hl hu hε
    · exact ⟨q, hq.one_lt, abs_lt.mpr (by constructor <;> linarith)⟩
  · exact ⟨p, hp.one_lt, abs_lt.mpr (by constructor <;> linarith)⟩

/-- At zero, first move slightly towards any positive rate, then approximate. -/
theorem LeibnizZ.approx_positive (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p)
    (hr : r ∈ spectrum d) (h0 : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℕ, 1 < x ∧ 0 < d x ∧ |rate d x - r| < ε := by
  have hp' : 1 < p := by
    by_contra! he
    rw [show p = 1 by omega, h.one] at ha
    omega
  have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp')
  have hpR : 0 < rate d p := by unfold rate; positivity
  -- The gap construction needs a strictly positive modulus d x. Even for
  -- r = 0 we can move to t > 0 within ε/2, then approximate t to within
  -- min(t, ε/2) so that the approximating rate stays positive.
  let t := max r (min (ε/2) (rate d p))
  have htr : r ≤ t := le_max_left _ _
  have ht : 0 < t := lt_of_lt_of_le (lt_min (by positivity) hpR) (le_max_right _ _)
  have hte : t ≤ r + ε/2 := max_le (by linarith)
    ((min_le_left _ _).trans (by linarith))
  have htm : t ∈ spectrum d := by
    exact ⟨fun a hb => (hr.1 a hb).trans htr, fun b hb =>
      max_le (hr.2 b hb) ((min_le_right _ _).trans ((h.rate_mem hp').2 b hb))⟩
  obtain ⟨x, hx, he⟩ := h.approx_rate htm (lt_min ht (show 0 < ε/2 by positivity))
  have hxR : 0 < rate d x := by linarith [(abs_lt.mp (lt_min_iff.mp he).1).1]
  have hxL := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast hx)
  have he' := abs_lt.mp (lt_min_iff.mp he).2
  refine ⟨x, hx, ?_, abs_lt.mpr (by constructor <;> linarith)⟩
  unfold rate at hxR
  rw [lt_div_iff₀ hxL, zero_mul, lt_div_iff₀ (by positivity), zero_mul] at hxR
  exact_mod_cast hxR

end ArithmeticDerivative.Collision
