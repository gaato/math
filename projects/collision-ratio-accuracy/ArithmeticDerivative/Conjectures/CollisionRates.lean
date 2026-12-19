module

public import ArithmeticDerivative.Basic
public import ArithmeticDerivative.Conjectures.CollisionRates.Corollaries
public import ArithmeticDerivative.Conjectures.CollisionRates.Ratios
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision rates for generalized and ordinary arithmetic derivatives

Limits proves the sequence formulation. Coverage treats the uniform version.
For the ordinary derivative the full interval is compact. The upper
endpoint is attained exactly in an explicit infinite family.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

/-- The prime rates of the ordinary derivative range from a limit of zero to the rate at two. -/
theorem ordinary_spectrum (hd : ∀ p : ℕ, p.Prime → d p = 1) :
    spectrum d = Set.Icc 0 (1/(2 * Real.log 2)) := by
  have lp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hp' (p : ℕ) (hp : p.Prime) : rate d p = 1 / ((p : ℝ) * Real.log p) := by
    rw [rate, hd p hp, Int.cast_one, div_mul_eq_div_div]
  have low (p : ℕ) (hp : p.Prime) : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have lowlog (p : ℕ) (hp : p.Prime) : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (low p hp)
  ext r
  constructor
  · intro hr
    refine ⟨hr.1 0 ?_, hr.2 _ ?_⟩
    · intro p hp
      rw [hp' p hp]
      exact div_nonneg zero_le_one (mul_nonneg (by positivity) (lp.le.trans (lowlog p hp)))
    · intro p hp
      rw [hp' p hp]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul (low p hp) (lowlog p hp) lp.le (by positivity))
  · intro hr
    constructor
    · intro a ha
      refine le_trans ?_ hr.1
      by_contra! hpos
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a * Real.log 2))
      obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
      have hpL := lp.trans_le (lowlog p hp)
      have e := ha p hp
      rw [hp' p hp, le_div_iff₀ (by have := hp.pos; positivity)] at e
      have hgt : 1 < (p : ℝ) * (a * Real.log 2) :=
        (div_lt_iff₀ (by positivity)).mp (hN.trans_le (by exact_mod_cast hNp))
      linarith only [e, hgt,
        mul_le_mul_of_nonneg_left (lowlog p hp) (show (0 : ℝ) ≤ a*p by positivity)]
    · intro b hb
      have e := hb 2 Nat.prime_two
      rw [hp' _ Nat.prime_two, Nat.cast_ofNat] at e
      exact hr.2.trans e

/-- The full classical interval persists, with one common reduced pair, and
the n-window may be chosen arbitrarily far out. -/
theorem LeibnizZ.ordinary_coverage (h : LeibnizZ d) (hd : ∀ p : ℕ, p.Prime → d p = 1)
    {m : ℕ} (hm : 0 < m) (K S : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ, X < n ∧ S * (n-X) < X ∧
      ∀ r ∈ Set.Icc (0 : ℝ) (1/(2 * Real.log 2)), ∃ c : ℕ,
        RateHit d m K r ε n c ∧ 0 < d (c*n) := by
  exact h.compact_coverage (show 0 < 2 by decide)
    (by rw [hd _ Nat.prime_two]; decide) hm K S hε isCompact_Icc
    (ordinary_spectrum hd).symm.subset (fun _ hr => hr.1)

theorem slope_bound (h : LeibnizZ d) (hd : ∀ p : ℕ, p.Prime → d p = 1)
    {a : ℕ} (ha : 1 < a) (n : ℕ) (ho : ∀ p : ℕ, p.Prime → p ∣ n → a ≤ p) :
    a * Real.log a * slope d n ≤ Real.log n := by
  have hl := Real.log_pos (show (1:ℝ) < a by exact_mod_cast ha)
  induction n using Nat.strong_induction_on
  next n ih =>
    by_cases hn : 1 < n
    · by_cases hp : n.Prime
      · have hb : (a:ℝ) ≤ n := by exact_mod_cast ho n hp (dvd_refl n)
        have hlog := Real.log_le_log (by positivity) hb
        rw [slope, hd _ hp, Int.cast_one, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        rw [mul_comm]
        exact mul_le_mul hlog hb (by positivity) (hl.le.trans hlog)
      obtain ⟨x,y,hx,hy,he⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
      have hx' : 0 < x := Nat.pos_of_mul_pos_right (by rw [he]; omega : 0 < x*y)
      have hy' : 0 < y := Nat.pos_of_mul_pos_left (by rw [he]; omega : 0 < x*y)
      have ex := ih x hx (fun p hp e => ho p hp (he ▸ dvd_mul_of_dvd_left e y))
      have ey := ih y hy (fun p hp e => ho p hp (he ▸ dvd_mul_of_dvd_right e x))
      rw [← he, h.slope_mul hx' hy', Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        mul_add]
      exact add_le_add ex ey
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · simp [slope]
      simp [slope, h.one]

/-- On odd inputs the maximum at two is replaced by the prime rate at three. -/
theorem odd_slope (h : LeibnizZ d) (hd : ∀ p : ℕ, p.Prime → d p = 1)
    (n : ℕ) (ho : ¬ 2 ∣ n) :
    3 * Real.log 3 * slope d n ≤ Real.log n := by
  have hl := slope_bound h hd (show 1 < 3 by decide) n fun p hp hpn => by
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; contradiction
    omega
  simpa using hl

theorem ordinary_two_power_rate (h : LeibnizZ d) (hd : d 2 = 1)
    {k : ℕ} (hk : 0 < k) : rate d (2^k) = 1/(2 * Real.log 2) := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  change slope d (2^k) / Real.log ↑((2:ℕ)^k) = _
  rw [h.slope_pow (by decide), Nat.cast_pow, Real.log_pow, mul_div_mul_left _ _
    (show (k : ℝ) ≠ 0 by positivity), slope, hd, Nat.cast_ofNat, Int.cast_one, div_mul_eq_div_div]

theorem ordinary_power_drop (h : LeibnizZ d) (hd : ∀ p : ℕ, p.Prime → d p = 1)
    {k : ℕ} (hk : 4 ≤ k) : 0 < dropAt d (2^k) := by
  let n : ℕ := 2 ^ k
  have hn : 16 ≤ n := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
  have hno : ¬ 2 ∣ n+1 := by
    have hv : 2 ∣ n := dvd_pow_self 2 (by omega)
    omega
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := odd_slope h hd (n+1) hno
  have hlog : Real.log ↑(n+1) ≤ ((k : ℝ)+1) * Real.log 2 := by
    have hsize : n+1 ≤ 2^(k+1) := by rw [pow_succ]; change n+1 ≤ n*2; omega
    have hi := Real.log_le_log (show (0 : ℝ) < ↑(n+1) by positivity)
      (show (↑(n+1) : ℝ) ≤ ↑((2 : ℕ)^(k+1)) by exact_mod_cast hsize)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_succ k] at hi
  have hs : 3 * slope d (n+1) ≤ k+1 := by
    apply (mul_le_mul_iff_left₀ ht).mp
    have h₂₃ : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    rcases le_total 0 (slope d (n+1)) with hpos|hneg
    · linarith only [he, hlog, mul_le_mul_of_nonneg_right h₂₃ hpos]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg ht.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le, ht]
  have hs' : 3 * (d (n+1) : ℝ) ≤ (k+1 : ℝ) * ((n : ℝ) + 1) := by
    rw [slope, Nat.cast_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hs
    exact hs
  have hleft : 2 * (d n : ℝ) = (k : ℝ) * n := by
    have e : slope d n = (k : ℝ) * (1/2) := by
      unfold n
      rw [h.slope_pow (by decide), slope, hd _ Nat.prime_two, Int.cast_one, Nat.cast_ofNat]
    rw [slope, div_eq_iff (by positivity)] at e
    linarith only [e]
  have hright : (d (n+1) : ℝ) < d n := by
    have kn : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have nn : (16 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hleft, hs', kn, nn, mul_nonneg (sub_nonneg.mpr kn) (sub_nonneg.mpr nn)]
  exact sub_pos.mpr (by exact_mod_cast hright)

/-- An explicit collision at each k ≥ 4. Its left endpoint is a power of two
and attains the global maximum of the ordinary rate exactly. -/
theorem LeibnizZ.extremal (h : LeibnizZ d) (hd : ∀ p : ℕ, p.Prime → d p = 1)
    {k : ℕ} (hk : 4 ≤ k) :
    let n := 2 ^ k
    let j := (dropAt d n).toNat
    let c := 4 ^ j
    0 < j ∧ c*n = 2 ^ (k + 2*j) ∧ d (c*n) = d (c*(n+1)) ∧
      rate d (c*n) = 1/(2 * Real.log 2) := by
  let n : ℕ := 2 ^ k
  let j := (dropAt d n).toNat
  let c : ℕ := 4 ^ j
  have hg : 0 < dropAt d n := ordinary_power_drop h hd hk
  have he : c*n = 2^(k + 2*j) := by
    rw [pow_add, pow_mul, mul_comm]
    rfl
  have hc : d c = c * dropAt d n := by
    have e := h.pow (h.self_pow 2) j
    rw [hd _ Nat.prime_two, mul_one, show (j : ℤ) = dropAt d n from Int.toNat_of_nonneg hg.le] at e
    exact e
  refine ⟨show 0 < j by omega, he, ?_, ?_⟩
  · exact (h.gap_iff n c).mpr hc
  · change rate d (c*n) = _
    rw [he]
    exact ordinary_two_power_rate h (hd _ Nat.prime_two) (by omega)

/-- With reduced pair n,n+1 the gap must have integral slope.
For the ordinary rule this excludes every 2*4^j. -/
theorem odd_exponent_impossible (h : LeibnizZ d) (hd : d 2 = 1) (n j : ℕ) :
    let c := 2 * 4 ^ j
    d (c*n) ≠ d (c*(n+1)) := by
  let c : ℕ := 2 * 4 ^ j
  have hc : 0 < c := by unfold c; positivity
  dsimp only
  intro he
  have he' := (h.gap_iff n c).mp he
  have eqn : 2 * d c = (c : ℤ) * (1 + 2 * j) := by
    have e : d (4 ^ j) = (↑((4 : ℕ)^j) : ℤ) * j := by
      simpa only [hd, mul_one, show (2:ℕ)^2 = 4 by decide] using h.pow (h.self_pow 2) j
    unfold c
    rw [h, hd, e, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hfalse : 2 * dropAt d n = 1 + 2 * j := by
    apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
    rw [mul_left_comm, ← he', eqn]
  omega

/-- The ordinary derivative in the signed codomain of the rate theorems. -/
theorem ordinary_rule : LeibnizZ (fun n => (D n : ℤ)) := by
  intro a b
  simp only [D_mul, Nat.cast_add, Nat.cast_mul]

/-- Specialize the exact equivalence to the library's executable derivative. -/
theorem ordinary_iff (r : ℝ) :
    HasRate (fun n => (D n : ℤ)) r ↔ 0 ≤ r ∧ r ≤ 1 / (2 * Real.log 2) := by
  have hd (p : ℕ) (hp : p.Prime) : (D p : ℤ) = 1 := by rw [D_prime hp]; rfl
  have hn : (fun n => (D n : ℤ)) ≠ 0 := by
    intro he
    have h2 := congrFun he 2
    change (D 2 : ℤ) = 0 at h2
    rw [hd 2 Nat.prime_two] at h2
    contradiction
  rw [ordinary_rule.collision_iff hn, ordinary_spectrum hd]
  rfl

end ArithmeticDerivative.Collision
