module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The collision equation and integral slopes

For positive n and c, the pair c*n, c*(n+1) has equal outputs exactly when
the slope d(c)/c equals the drop d(n) − d(n+1). The elementary existence
proof and the proof with prescribed rates use this same equation.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

def LeibnizZ (d : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, d (m * n) = d m * n + m * d n

variable {d : ℕ → ℤ}

theorem LeibnizZ.zero (h : LeibnizZ d) : d 0 = 0 := by simpa using h 0 0

theorem LeibnizZ.one (h : LeibnizZ d) : d 1 = 0 := by
  have he := h 1 1
  simp only [one_mul, Nat.cast_one, mul_one] at he
  omega

theorem LeibnizZ.negate (h : LeibnizZ d) : LeibnizZ (-d) := by
  intro x y
  simp only [Pi.neg_apply, h x y]
  ring

/-- The integral slope at a product is the sum of the two slopes. -/
theorem LeibnizZ.mul (h : LeibnizZ d) {x y : ℕ} {a b : ℤ}
    (hx : d x = x * a) (hy : d y = y * b) :
    d (x * y) = ↑(x * y) * (a + b) := by
  rw [h, hx, hy, Nat.cast_mul]
  ring

theorem LeibnizZ.pow (h : LeibnizZ d) {x : ℕ} {a : ℤ} (hx : d x = x * a) (k : ℕ) :
    d (x ^ k) = ↑(x ^ k) * (k * a) := by
  induction k with
  | zero => simp [h.one]
  | succ k ih =>
    rw [pow_succ, h.mul ih hx, Nat.cast_succ]
    ring

/-- Every value of the derivative is an integral slope, by using x^x. -/
theorem LeibnizZ.self_pow (h : LeibnizZ d) (x : ℕ) :
    d (x ^ x) = ↑(x ^ x) * d x := by
  by_cases hx : x = 0
  · simp [hx, h.one, h.zero]
  have aux (k : ℕ) : (x : ℤ) * d (x ^ k) = ↑(x ^ k) * (k * d x) := by
    induction k with
    | zero => simp [h.one]
    | succ k ih =>
      rw [pow_succ, h, Nat.cast_mul, Nat.cast_succ]
      linarith only [congrArg (fun t : ℤ => t * x) ih]
  apply mul_left_cancel₀ (show (x : ℤ) ≠ 0 by exact_mod_cast hx)
  rw [aux]
  ring

/-- Round M u^k up to a multiple of v^j, where v^j ≤ u^k < v^(j+1).
The multiplier is bounded independently of k. -/
theorem round_up {u v : ℕ} (hu : 0 < u) (huv : u < v) (M k : ℕ) (hM : 0 < M) :
    ∃ j t : ℕ, j ≤ k ∧ t ≤ M * v ∧ v ^ j ≤ u ^ k ∧
      M * u ^ k < t * v ^ j ∧ t * v ^ j ≤ (M + 1) * u ^ k := by
  have hv : 1 < v := by omega
  have hw := Nat.pow_pos hu (n := k)
  let j := Nat.log v (u ^ k)
  have hlow : v ^ j ≤ u ^ k := Nat.pow_log_le_self v hw.ne'
  have hhigh : u ^ k < v ^ j * v := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hv _
  have hj : j ≤ k := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_right hv hlt).not_ge (hlow.trans (Nat.pow_le_pow_left huv.le k))
  let t := (M * u ^ k) / (v ^ j) + 1
  have hpos : 0 < v ^ j := by positivity
  refine ⟨j, t, hj, ?_, hlow, ?_, ?_⟩
  · apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul hpos, mul_assoc, mul_comm v]
    exact Nat.mul_lt_mul_of_pos_left hhigh hM
  · rw [mul_comm t]
    exact Nat.lt_mul_div_succ _ hpos
  · dsimp [t]
    rw [add_mul, one_mul, add_mul, one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hlow

/-- The powers of 2 and 3 yield distinct positive arguments of equal integral slope.
Zero slope at 2 already gives such a pair with 1. -/
private theorem equal_slopes (h : LeibnizZ d) (h₂ : 0 ≤ d 2) (h₃ : 0 ≤ d 3) :
    ∃ x y : ℕ, ∃ s : ℤ, 0 < x ∧ x < y ∧ 0 ≤ s ∧ d x = x * s ∧ d y = y * s := by
  by_cases hz : d 2 = 0
  · exact ⟨1, 2, 0, by decide, by decide, le_rfl, by simp [h.one], by simp [hz]⟩
  let x := (2 ^ 2 : ℕ) ^ (d 3).toNat
  let y := (3 ^ 3 : ℕ) ^ (d 2).toNat
  have hx : 0 < x := by unfold x; positivity
  have hy : 1 < y := Nat.one_lt_pow (by omega) (by decide : 1 < (3 ^ 3 : ℕ))
  have cop : x.Coprime y :=
    (((show Nat.Coprime 2 3 by decide).pow_left 2).pow_left _).pow_right 3 |>.pow_right _
  have hne : x ≠ y := by
    intro he
    rw [he] at cop
    exact hy.ne' ((Nat.coprime_self y).mp cop)
  have dx : d x = x * (d 2 * d 3) := by
    unfold x
    rw [h.pow (h.self_pow 2), Int.toNat_of_nonneg h₃, mul_comm (d 3)]
  have dy : d y = y * (d 2 * d 3) := by
    unfold y
    rw [h.pow (h.self_pow 3), Int.toNat_of_nonneg h₂]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x, y, _, hx, hlt, mul_nonneg h₂ h₃, dx, dy⟩
  · exact ⟨y, x, _, by omega, hgt, mul_nonneg h₂ h₃, dy, dx⟩

/-- A larger integer may have strictly smaller slope even after truncation at zero. -/
theorem LeibnizZ.reversal (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ u v : ℕ, ∃ A b : ℤ, 1 < u ∧ u < v ∧ max 0 b < A ∧
      d u = u * A ∧ d v = v * b := by
  have neg (s : ℕ) (hs : 1 < s) (he : d s ≤ 0) :
      ∃ u v : ℕ, ∃ A b : ℤ, 1 < u ∧ u < v ∧ max 0 b < A ∧
        d u = u * A ∧ d v = v * b := by
    have hp' : 1 < p := by
      by_contra! hle
      rw [show p = 1 by omega, h.one] at ha
      omega
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (p ^ p) (Nat.one_lt_pow (show s ≠ 0 by omega) hs)
    exact ⟨_, _, _, _, Nat.one_lt_pow hp.ne' hp', hk,
      by rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) he)]; exact ha,
      h.self_pow p, h.pow (h.self_pow s) k⟩
  by_cases h₂ : d 2 ≤ 0
  · exact neg 2 (by decide) h₂
  by_cases h₃ : d 3 ≤ 0
  · exact neg 3 (by decide) h₃
  obtain ⟨x, y, s, hx, hxy, hs, dx, dy⟩ :=
    equal_slopes h (by omega) (by omega)
  -- Both powers have slope k*s. Once (y/x)^k exceeds p^p, we can multiply
  -- x^k by p^p to raise its slope by d p and still stay below y^k.
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hgt : (1 : ℚ) < y / (x : ℚ) := (one_lt_div hx').mpr (by exact_mod_cast hxy)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((p ^ p : ℕ) : ℚ) hgt
  rw [div_pow, lt_div_iff₀ (pow_pos hx' _)] at hk
  have hu : p ^ p * x ^ k < y ^ k := by exact_mod_cast hk
  have hp' : 1 < p := by
    by_contra! he
    rw [show p = 1 by omega, h.one] at ha
    omega
  have hu' : 1 < p ^ p * x ^ k :=
    (Nat.one_lt_pow hp.ne' hp').trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨_, _, _, _, hu', hu, ?_, h.mul (h.self_pow p) (h.pow dx k), h.pow dy k⟩
  rw [max_eq_right (by positivity : 0 ≤ (k : ℤ) * s)]
  omega

/-- The signed decrease on a consecutive pair. -/
def dropAt (d : ℕ → ℤ) (n : ℕ) : ℤ := d n - d (n + 1)

/-- An adjacent reduced pair collides exactly when the gap has the required slope. -/
theorem LeibnizZ.gap_iff (h : LeibnizZ d) (n c : ℕ) :
    d (c * n) = d (c * (n + 1)) ↔ d c = c * dropAt d n := by
  rw [h, h c (n + 1), Nat.cast_succ]
  unfold dropAt
  constructor <;> intro he <;> linarith only [he]

/-- At a fixed reduced pair the common value divided by the gap is fixed.
In particular two positive gaps cannot give common values of opposite signs. -/
theorem LeibnizZ.common_value (h : LeibnizZ d) {n c : ℕ}
    (he : d (c * n) = d (c * (n + 1))) :
    d (c * n) = c * (d n + n * dropAt d n) := by
  rw [h, (h.gap_iff n c).mp he]
  ring

/-- Produce a fixed representative of any occurring residue before choosing m. -/
theorem LeibnizZ.seed (h : LeibnizZ d) {p : ℕ} (ha : 0 < d p) {x : ℕ} (hx : 0 < x) :
    ∃ w : ℕ, ∃ z : ℤ, 0 < w ∧ d w = w * z ∧ z % d p = dropAt d x % d p := by
  -- We need the coefficient −1 on d (x+1) only modulo d p. Using d p − 1
  -- instead lets us realize the residue with a natural exponent.
  let k := (d p - 1).toNat
  let w := x ^ x * ((x + 1) ^ (x + 1)) ^ k
  let z := d x + (k : ℤ) * d (x + 1)
  have hw : d w = w * z := h.mul (h.self_pow x) (h.pow (h.self_pow (x + 1)) k)
  refine ⟨w, z, by unfold w; positivity, hw, ?_⟩
  rw [show z = dropAt d x + d p * d (x + 1) by
    have hk : (k : ℤ) = d p - 1 := Int.toNat_of_nonneg (by omega)
    unfold z dropAt
    rw [hk]
    ring]
  exact Int.add_mul_emod_self_left _ _ _

/-- The slope equation gives the common value and a lower bound for it. -/
theorem LeibnizZ.scaled_drop (h : LeibnizZ d) {c n K : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hdn : 0 < d n)
    (hdc : d c = c * dropAt d n) (hz : 2 * (K : ℤ) < dropAt d n) :
    d (c*n) = c * (d n + n * dropAt d n) ∧
    d (c*(n+1)) = c * (d n + n * dropAt d n) ∧
    (K : ℤ) * ↑(c*(n+1)) < d (c*n) := by
  have he := (h.gap_iff n c).mpr hdc
  have hformula := h.common_value he
  refine ⟨hformula, he.symm.trans hformula, ?_⟩
  have hr : (K : ℤ) * (n + 1 : ℤ) < d n + n * dropAt d n := by
    calc
      (K : ℤ) * (n + 1 : ℤ) ≤ (K : ℤ) * (2 * (n : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = (n : ℤ) * (2 * (K : ℤ)) := by ring
      _ < (n : ℤ) * dropAt d n := mul_lt_mul_of_pos_left hz (by positivity)
      _ < d n + n * dropAt d n := by omega
  rw [hformula, Nat.cast_mul, Nat.cast_succ, mul_left_comm]
  exact mul_lt_mul_of_pos_left hr (by positivity)

end ArithmeticDerivative.Collision
