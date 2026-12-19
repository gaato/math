module

public import NumberTheory.RationalHeight.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Rational heights under multiplication and powers

The binary length bounds every prime valuation at once, independently
of its sign.
-/

@[expose] public section
namespace NumberTheory.RationalHeight

variable {x y : ℚ} {p m n : ℕ}

theorem height_pos (x : ℚ) : 0 < height x := x.den_pos.trans_le (le_max_right _ _)

theorem height_mul_le (x y : ℚ) : height (x*y) ≤ height x * height y := by
  rw [height_iff,Rat.num_mul,Rat.den_mul]
  exact ⟨(Int.natAbs_ediv_le_natAbs ..).trans (by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)),
    (Nat.div_le_self ..).trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))⟩

@[simp] theorem height_inv (x : ℚ) : height x⁻¹ = height x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [height,height,Rat.num_inv,Rat.den_inv_of_ne_zero hx,Int.natAbs_mul,Int.natAbs_natCast]
  rcases lt_or_gt_of_ne (Rat.num_ne_zero.mpr hx) with h|h
  · simp [Int.sign_eq_neg_one_of_neg h,max_comm]
  simp [Int.sign_eq_one_of_pos h,max_comm]

theorem height_div_le (x y : ℚ) : height (x/y) ≤ height x * height y := by
  rw [div_eq_mul_inv]
  simpa using height_mul_le x y⁻¹

@[simp] theorem height_pow (x : ℚ) (n : ℕ) : height (x^n) = height x ^ n := by
  rw [height,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,height,max_pow]

@[simp] theorem height_zpow (x : ℚ) (n : ℤ) : height (x^n) = height x ^ n.natAbs := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

theorem height_nat (hn : 0 < n) : height (n : ℚ) = n := by
  simpa [height] using (show 1 ≤ n from hn)

theorem height_int {z : ℤ} (hz : z ≠ 0) : height (z : ℚ) = z.natAbs := by
  simpa [height] using (show 1 ≤ z.natAbs from Int.natAbs_pos.mpr hz)

/-- Binary length of the larger absolute coordinate in the reduced pair. -/
def bits (x : ℚ) := Nat.log 2 (height x) + 1

theorem bits_pos (x : ℚ) : 0 < bits x := Nat.succ_pos _

theorem bits_le (x : ℚ) : bits x ≤ height x :=
  Nat.log_lt_self 2 (height_pos x).ne'

theorem height_lt (x : ℚ) : height x < 2^(bits x) :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem bits_pow (x : ℚ) : 2^(bits x) ≤ 2 * height x := by
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (height_pos x).ne')

theorem bits_of_height (h : height y ≤ m*height x^n) : bits y ≤ m+n*bits x := by
  have he : height y < 2^(m+n*bits x) := by
    rw [pow_add,mul_comm n, pow_mul]
    exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide : 1 < 2))
      (pow_pos (height_pos x) n)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_lt x).le n)))
  exact Nat.log_lt_of_lt_pow (height_pos y).ne' he

/-- The height pays the full cost of the largest prime power in either
coordinate. The input may be zero by the convention on valuations. -/
theorem val_height (hp : p.Prime) (x : ℚ) : p^(padicValRat p x).natAbs ≤ height x := by
  have h (z : ℤ) (hz : z.natAbs ≤ height x) :
      padicValInt p z ≤ Nat.log p (height x) := by
    by_cases he : z = 0
    · simp [he]
    have hd := Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p := p) z)
    rw [Int.natAbs_pow,Int.natAbs_natCast] at hd
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (Int.natAbs_pos.mpr he) hd).trans hz)
  have hn := h x.num (le_max_left _ _)
  have hd := h x.den (by simpa using (show x.den ≤ height x from le_max_right _ _))
  rw [padicValInt.of_nat] at hd
  rw [padicValRat_def]
  exact (Nat.pow_le_pow_right hp.pos (show
    ((padicValInt p x.num : ℤ) - multiplicity p x.den).natAbs ≤ Nat.log p (height x)
    by omega)).trans (Nat.pow_log_le_self _ (height_pos x).ne')

theorem val_bits (hp : p.Prime) (x : ℚ) : (padicValRat p x).natAbs ≤ bits x :=
  (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le _).trans (val_height hp x))).trans (Nat.le_succ _)

/-- Polynomial growth beaten by a binary exponential, with an elementary
constant valid also at degree zero. -/
theorem polynomial_square (d t : ℕ) : (t^d)^2 ≤ ((2*d)^d)^2 * 2^t := by
  by_cases hd : d = 0
  · simp [hd,Nat.one_le_pow]
  let q := t / (2*d)
  have hp : 0 < 2*d := by omega
  have hl : t < 2*d*(q+1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q)
  have hq : q+1 ≤ 2^q := Nat.lt_pow_self (by decide)
  calc
    _ ≤ ((2*d*2^q)^d)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (hl.le.trans (Nat.mul_le_mul_left _ hq)) d) _
    _ = ((2*d)^d)^2 * 2^(2*d*q) := by
      rw [mul_pow,mul_pow,← pow_mul 2 q,← pow_mul 2 (q*d),show q*d*2 = 2*d*q by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le t (2*d)))

/-- An effective solution of H ≤ C (log₂ H + 1)^d for rational height. -/
theorem height_cutoff (h : height x ≤ m*bits x^n) :
    height x ≤ 2 * (m * (2*n)^n)^2 := by
  have hh : height x ^ 2 ≤ 2 * (m * (2*n)^n)^2 * height x := by
    calc
      _ ≤ (m*bits x^n)^2 := Nat.pow_le_pow_left h _
      _ ≤ m^2 * (((2*n)^n)^2 * (2*height x)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ ((polynomial_square n (bits x)).trans
          (Nat.mul_le_mul_left _ (bits_pow x)))
      _ = _ := by ring
  rw [sq] at hh
  exact Nat.le_of_mul_le_mul_right hh (height_pos x)

/-- Substitute the first cutoff back into the logarithm. -/
def cutoff (m d : ℕ) :=
  m * (Nat.log 2 (2 * (m * (2*d)^d)^2) + 1)^d

theorem height_cutoff_refined (h : height x ≤ m*bits x^n) : height x ≤ cutoff m n :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.log_mono_right (height_cutoff h)) 1) _))

end NumberTheory.RationalHeight
