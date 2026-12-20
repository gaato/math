module

public import ArithmeticDerivative.Pasten.Neighbours
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least possible weight at an isolated prime power
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

variable {a b x q j B A k : ℕ}

/-- Positive generator of the possible weighted derivatives of x
when x > 1. -/
def content (x : ℕ) : ℕ := (x.primeFactors.gcd (coeff x)).natAbs

theorem content_pos (hx : 1 < x) : 0 < content x := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx.ne'
  exact Int.natAbs_pos.mpr (gcd_ne_zero_iff.mpr ⟨p,
    Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
    (coeff_pos (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).ne'⟩)

theorem attainable (x : ℕ) (v : ℤ) :
    (∃ f, deriv f x = v) ↔ content x ∣ v.natAbs := by
  rw [content,Int.natAbs_dvd_natAbs]
  constructor
  · rintro ⟨f,rfl⟩
    exact Finset.dvd_sum fun p hp => dvd_mul_of_dvd_left (gcd_dvd hp) _
  rintro ⟨z,rfl⟩
  obtain ⟨g,hg⟩ := Finset.gcd_eq_sum_mul x.primeFactors (coeff x)
  refine ⟨fun p => g p*z,?_⟩
  rw [deriv,hg,sum_mul]
  simp only [mul_assoc]

def minDigit (x A : ℕ) := content x / Nat.gcd (content x) A

theorem minDigit_pos (hx : 1 < x) (A : ℕ) : 0 < minDigit x A :=
  Nat.div_pos (Nat.le_of_dvd (content_pos hx) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (content_pos hx))

theorem minDigit_dvd (hx : 1 < x) :
    minDigit x A ∣ k ↔ content x ∣ A*k := by
  have hg := Nat.gcd_pos_of_pos_left A (content_pos hx)
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  conv_rhs =>
    lhs
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (content x) A)]
  exact (Nat.mul_dvd_mul_iff_left hg).symm

theorem minDigit_witness (hx : 1 < x) (A : ℕ) :
    ∃ f, deriv f x = (A:ℤ) * minDigit x A := by
  rw [attainable,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,← minDigit_dvd hx]

/-- Coefficient of the prime in the derivative of q^j. -/
def powerCoeff (q j : ℕ) := j*q^(j-1)

theorem powerCoeff_mul (q : ℕ) (hj : 0 < j) :
    powerCoeff q j * q = j*q^j := by
  rw [powerCoeff,mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

theorem power_deriv (f : ℕ → ℤ) (hq : q.Prime) (hj : 0 < j) :
    deriv f (q^j) = (powerCoeff q j:ℤ) * f q := by
  apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne_zero)
  rw [prime_mul_deriv_pow f hq,← mul_assoc (q:ℤ),← Nat.cast_mul,
    mul_comm q (powerCoeff q j),powerCoeff_mul q hj,Nat.cast_mul]
  ring

theorem Neighbours.one_lt (h : Neighbours x q j) : 1 < x := by
  have hl : 9 ≤ q^j := (Nat.pow_le_pow_left (show 3 ≤ q from h.2.1) 2).trans
    (Nat.pow_le_pow_right h.1.pos h.2.2.1)
  rcases h.2.2.2 with he|he <;> omega

theorem Neighbours.coprime (h : Neighbours x q j) : x.Coprime (q^j) := by
  rcases h.2.2.2 with he|he
  · rw [← he]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  rw [← he]
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm

/-- Divisibility forces a possibly much larger coefficient than
the bound using only the radical. -/
theorem Neighbours.content_lower (h : Neighbours x q j)
    (ha : 0 < a) (hb : 0 < b) (t : Layout a b x (q^j) 1) (hs : Small a b B) :
    minDigit x (powerCoeff q j) ≤ B := by
  obtain ⟨f,hf,he,hw⟩ := hs
  obtain ⟨hd,hne⟩ := t.one_deriv ha hb he hw
  have hj := h.2.2.1
  rw [power_deriv f h.1 (by omega)] at hd hne
  have hl := (attainable _ _).mp ⟨f,hd⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast,← minDigit_dvd h.one_lt] at hl
  have hn : f q ≠ 0 := fun hz => hne (by rw [hz,mul_zero])
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hl).trans (hf q)

theorem Neighbours.minDigit_bound (h : Neighbours x q j) :
    x ≤ radical x * j * minDigit x (powerCoeff q j) := by
  let A := powerCoeff q j
  let E := minDigit x A
  obtain ⟨f,hf⟩ := minDigit_witness h.one_lt A
  have hj : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) h.2.2.1
  have hd := dvd_radical_deriv x f
  rw [hf,← Nat.cast_mul,← Nat.cast_mul,Int.natCast_dvd_natCast] at hd
  have hd' := dvd_mul_of_dvd_left hd q
  rw [show radical x * (A * minDigit x A) * q =
    q^j * (radical x * j * E) by
    rw [show radical x * (A * minDigit x A) * q = radical x * (A*q) * E by unfold E; ring,
      powerCoeff_mul q hj]; ring] at hd'
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.radical_pos x) hj)
    (minDigit_pos h.one_lt A)) (h.coprime.dvd_of_dvd_mul_left hd')

end ArithmeticDerivative.Pasten
