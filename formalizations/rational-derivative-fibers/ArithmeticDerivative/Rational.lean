module

public import ArithmeticDerivative.Basic

/-!
# Rational inputs

Use the numerator and denominator for computation. The representation lemma
proves that using an unreduced fraction gives the same answer.
-/

@[expose] public section
namespace ArithmeticDerivative

def Lq (x : ℚ) : ℚ := L x.num.natAbs - L x.den
def Dq (x : ℚ) : ℚ := x * Lq x

@[simp] theorem Lq_zero : Lq 0 = 0 := by simp [Lq]
@[simp] theorem Dq_zero : Dq 0 = 0 := by simp [Dq]

@[simp] theorem Lq_natCast (n : ℕ) : Lq n = L n := by simp [Lq]

@[simp] theorem Dq_natCast (n : ℕ) : Dq n = D n := by
  rw [Dq, Lq_natCast, cast_D]

@[simp] theorem Lq_one : Lq 1 = 0 := by simp [Lq]
@[simp] theorem Dq_one : Dq 1 = 0 := by simp [Dq]

@[simp] theorem Lq_neg (x : ℚ) : Lq (-x) = Lq x := by simp [Lq]
@[simp] theorem Dq_neg (x : ℚ) : Dq (-x) = -Dq x := by simp [Dq]

theorem Lq_repr {a : ℤ} {b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Lq ((a : ℚ) / b) = L a.natAbs - L b := by
  let x := (a : ℚ) / b
  have hx : x ≠ 0 := div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)
  have h : x.num * (b : ℤ) = a * (x.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← x.mul_den_eq_num]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    dsimp [x]
    field_simp
  have e := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at e
  have key := congrArg L e
  rw [L_mul (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) hb,
    L_mul (Int.natAbs_ne_zero.mpr ha) x.den_nz] at key
  change L x.num.natAbs - L x.den = _
  linarith

theorem Lq_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Lq (x * y) = Lq x + Lq y := by
  have h : x * y = ↑(x.num * y.num) / (↑(x.den * y.den) : ℚ) := by
    push_cast
    rw [← div_mul_div_comm, x.num_div_den, y.num_div_den]
  rw [h, Lq_repr (mul_ne_zero (Rat.num_ne_zero.mpr hx) (Rat.num_ne_zero.mpr hy))
    (mul_ne_zero x.den_nz y.den_nz), Int.natAbs_mul,
    L_mul (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy)),
    L_mul x.den_nz y.den_nz]
  unfold Lq
  ring

theorem Dq_mul (x y : ℚ) : Dq (x * y) = Dq x * y + x * Dq y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Dq, Dq, Dq, Lq_mul hx hy]
  ring

theorem Dq_div (x y : ℚ) (hy : y ≠ 0) :
    Dq (x / y) = (Dq x * y - x * Dq y) / y ^ 2 := by
  have h := Dq_mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  rw [h]
  field_simp
  ring

theorem Lq_pow (x : ℚ) (k : ℕ) : Lq (x ^ k) = k * Lq x := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [pow_succ, Lq_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem Dq_pow_succ (x : ℚ) (k : ℕ) :
    Dq (x ^ (k + 1)) = (k + 1 : ℚ) * x ^ k * Dq x := by
  rw [Dq, Lq_pow, Dq, pow_succ]
  push_cast
  ring

/-- Agreement on naturals and the product rule force the value at every rational. -/
theorem Dq_unique (f : ℚ → ℚ)
    (ext : ∀ n : ℕ, f n = D n)
    (mul : ∀ x y, f (x * y) = f x * y + x * f y) : f = Dq := by
  have neg : f (-1) = 0 := by
    have h := mul (-1) (-1)
    have one : f 1 = 0 := by simpa using ext 1
    rw [neg_mul_neg, one_mul, one] at h
    linarith
  have ints (a : ℤ) : f a = Dq a := by
    cases a with
    | ofNat n => simpa using ext n
    | negSucc n =>
      have e : ((Int.negSucc n : ℤ) : ℚ) = -((↑(n+1 : ℕ)) : ℚ) := by simp
      rw [e, Dq_neg, Dq_natCast, ← neg_one_mul (↑(n+1 : ℕ) : ℚ), mul, neg, ext]
      ring
  funext x
  have h := mul x x.den
  rw [x.mul_den_eq_num, ints, ← x.mul_den_eq_num, Dq_mul, Dq_natCast, ext] at h
  exact (mul_right_cancel₀ (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0))
    (add_right_cancel h.symm)

end ArithmeticDerivative
