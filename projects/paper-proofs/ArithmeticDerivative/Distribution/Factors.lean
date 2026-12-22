module

public import ArithmeticDerivative.Distribution.PrimePowers
public import NumberTheory.Distribution.Strata
public import ArithmeticDerivative.Dynamics.Divisibility

/-!
# Removing a power of a prime from an input

A fixed coprime multiplier only translates the logarithmic derivative.
When the multiplier shares a prime with the test modulus, split into
the exponents divisible by the prime and the terminal stratum.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution
open Finset

variable {m c p j k u : ℕ}

/-- The translation depends on the multiplier and modulus alone. -/
theorem shift_scale (hm : 0 < m) (hc : m.Coprime c) (t : ℕ) :
    ∃ s : ℕ, ∀ u, m ∣ shift t (c*u) ↔ m ∣ shift s u := by
  obtain ⟨r,hr,he⟩ := NumberTheory.linear_residue hm hc (D c)
  have h₁ : D c + c*r ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr
    ((he r).mpr (Nat.mod_eq_of_lt hr))
  have h₂ : c*(m-r) + c*r ≡ 0 [MOD m] := by
    rw [← mul_add,Nat.sub_add_cancel hr.le,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_left _ _
  have hs := Nat.ModEq.add_right_cancel' _ (h₁.trans h₂.symm)
  refine ⟨t+(m-r),fun u => ?_⟩
  have h : shift t (c*u) ≡ c * shift (t+(m-r)) u [MOD m] := by
    have ha := (hs.mul_right u).add_right (c * D u + t*(c*u))
    rw [shift,D_mul,add_assoc]
    convert ha using 1
    unfold shift; ring
  rw [h.dvd_iff (dvd_refl _),hc.dvd_mul_left]

theorem power_derivative (hp : p.Prime) (j : ℕ) :
    p * D (p^j) = p^j * j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [D_pow_succ,D_prime hp,pow_succ]
    ring

theorem shift_power (hp : p.Prime) (hj : p ∣ j) (t u : ℕ) :
    shift t (p^j*u) = p^j * shift (t+j/p) u := by
  have he : D (p^j) = p^j * (j/p) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [power_derivative hp,mul_left_comm p,Nat.mul_div_cancel' hj]
  rw [shift,D_mul,he,shift]
  ring

theorem necessary_exponent (hp : p.Prime) (hu : ¬p ∣ u) {t : ℕ}
    (h : p^j ∣ shift t (p^j*u)) : p ∣ j := by
  have hd : p^j ∣ D (p^j) * u := by
    rw [shift,D_mul,add_assoc] at h
    exact (Nat.dvd_add_left (dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))).mp h
  obtain ⟨r,hr⟩ := ((hp.coprime_iff_not_dvd.mpr hu).pow_left j).dvd_mul_right.mp hd
  refine ⟨r, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) ?_⟩
  rw [← power_derivative hp,hr,mul_left_comm]

theorem shift_power_iff (hp : p.Prime) (hu : ¬p ∣ u) (hj : j ≤ k) (s t : ℕ) :
    s*p^k ∣ shift t (p^j*u) ↔ p ∣ j ∧ s*p^(k-j) ∣ shift (t+j/p) u := by
  by_cases h : p ∣ j
  · have he : s*p^k = p^j*(s*p^(k-j)) := by
      rw [mul_left_comm,← pow_add, Nat.add_sub_of_le hj]
    rw [shift_power hp h,he,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos j),and_iff_right h]
  exact iff_of_false (fun he => h (necessary_exponent hp hu
    (dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow p hj) s) he))) (fun hh => h hh.1)

end ArithmeticDerivative.Distribution
