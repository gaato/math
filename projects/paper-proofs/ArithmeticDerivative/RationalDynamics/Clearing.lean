module

public import ArithmeticDerivative.Rational
public import ArithmeticDerivative.Dynamics.Divisibility

/-!
# Common denominators of rational orbits

A product rule transfers the denominator problem for any finite window
to divisibility in the ordinary integer orbit of the proposed denominator.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalDynamics

open Function

/-- Extend the derivative on naturals by oddness. -/
def signedD : ℤ → ℤ
  | .ofNat n => D n
  | .negSucc n => -(D (n+1) : ℤ)

@[simp] theorem Dq_intCast (z : ℤ) : Dq (z : ℚ) = (signedD z : ℚ) := by
  cases z with
  | ofNat n => simp [signedD]
  | negSucc n =>
    change Dq ((-(↑(n+1) : ℤ) : ℤ) : ℚ) = ((-(D (n+1) : ℤ) : ℤ) : ℚ)
    rw [Int.cast_neg, Int.cast_natCast, Dq_neg, Dq_natCast, Int.cast_neg, Int.cast_natCast]

variable {x : ℚ} {m k : ℕ}

theorem den_dvd : x.den ∣ m ↔ ∃ z : ℤ, (m : ℚ)*x = z := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ)*x.num, by
      push_cast
      rw [mul_comm _ (k : ℚ), mul_assoc, x.den_mul_eq_num]⟩
  rintro ⟨z,h⟩
  have he : (m : ℤ)*x.num = z*x.den := by
    have hh := congrArg (· * (x.den : ℚ)) h
    rw [mul_assoc, x.mul_den_eq_num] at hh
    exact_mod_cast hh
  apply x.reduced.symm.dvd_of_dvd_mul_right
  simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr
    (show (x.den : ℤ) ∣ (m : ℤ)*x.num by rw [he]; exact dvd_mul_left _ _)

/-- A common denominator survives a step exactly when its derivative
still clears the starting point. -/
theorem step_iff (h : x.den ∣ m) : (Dq x).den ∣ m ↔ x.den ∣ D m := by
  obtain ⟨z,hz⟩ := den_dvd.mp h
  have he := congrArg Dq hz
  rw [Dq_mul, Dq_natCast, Dq_intCast] at he
  rw [den_dvd, den_dvd]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨signedD z-u, by rw [Int.cast_sub, ← he, hu, add_sub_cancel_right]⟩
  rintro ⟨u,hu⟩
  exact ⟨signedD z-u, by rw [Int.cast_sub, ← he, hu, add_sub_cancel_left]⟩

/-- A denominator for the initial segment including steps 0 and k. -/
def Clears (x : ℚ) (m k : ℕ) : Prop := ∀ i ≤ k, (Dq^[i] x).den ∣ m

theorem clears_succ : Clears x m (k+1) ↔ Clears x m k ∧ Clears x (D m) k := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi =>
      (step_iff (h i (by omega))).mp (by rw [← iterate_succ_apply' Dq]; exact h _ (by omega))⟩
  rintro ⟨h,h'⟩ (i|i) hi
  · exact h 0 (by omega)
  rw [iterate_succ_apply']
  exact (step_iff (h _ (by omega))).mpr (h' i (by omega))

/-- A finite duality between rational denominators and integer divisibility. -/
theorem clears_iff : Clears x m k ↔ ∀ i ≤ k, x.den ∣ D^[i] m := by
  induction k generalizing m with
  | zero => simp [Clears]
  | succ k ih =>
    rw [clears_succ, ih, ih]
    constructor
    · rintro ⟨h,h'⟩ (i|i) hi
      · exact h 0 (by omega)
      exact h' i (by omega)
    exact fun h => ⟨fun i hi => h i (by omega), fun i hi => h (i+1) (by omega)⟩

theorem clears_all_iff : (∀ i, (Dq^[i] x).den ∣ m) ↔ ∀ i, x.den ∣ D^[i] m :=
  ⟨fun h i => clears_iff.mp (fun j _ => h j) i le_rfl,
    fun h i => clears_iff.mpr (fun j _ => h j) i le_rfl⟩

/-- A stable multiple of the denominator clears the entire orbit. -/
theorem stable_clears (hd : x.den ∣ m) (hm : m ∣ D m) (i : ℕ) :
    (Dq^[i] x).den ∣ m := by
  induction i with
  | zero => exact hd
  | succ i ih => rw [iterate_succ_apply']; exact (step_iff ih).mpr (ih.trans hm)


/-- Integral coordinate in units of 1/m, used when x.den divides m. -/
def coord (m : ℕ) (x : ℚ) := ((m : ℚ)*x).num

theorem coord_cast (h : x.den ∣ m) : (coord m x : ℚ) = (m : ℚ)*x := by
  obtain ⟨z,hz⟩ := den_dvd.mp h
  simp [coord,hz]

theorem coord_div (hm : 0 < m) (h : x.den ∣ m) : (coord m x : ℚ)/m = x := by
  rw [coord_cast h,mul_div_cancel_left₀ _ (by positivity)]

end ArithmeticDerivative.RationalDynamics
