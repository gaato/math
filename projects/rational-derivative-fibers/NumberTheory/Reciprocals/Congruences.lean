module

public import NumberTheory.Reciprocals.Numerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The two unit congruences, Giuga and primary pseudoperfect numbers
-/

@[expose] public section
namespace NumberTheory

open Finset

variable {p n x y : ℕ}

/-- The two choices of (x,y) are (0,1) and (1,0). -/
def PrimeCongruences (x y n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → n/p + x ≡ y [MOD p]

def UnitFamily (x y n : ℕ) := 1 < n ∧ ¬n.Prime ∧ PrimeCongruences x y n

/-- Local definition. Primes give the same residue and are excluded. -/
def Giuga (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → n/p ≡ 1 [MOD p]

def InfiniteGiuga : Prop := {n | Giuga n}.Infinite

def OddGiuga : Prop := ∃ n, Odd n ∧ Giuga n

def PrimaryPseudoperfect (n : ℕ) : Prop :=
  1 < n ∧ Squarefree n ∧ S n.primeFactors + 1 / n = 1

def InfinitePrimary : Prop := {n | PrimaryPseudoperfect n}.Infinite
def OddPrimary : Prop := ∃ n, Odd n ∧ PrimaryPseudoperfect n

theorem PrimeCongruences.squarefree (h : PrimeCongruences x y n) (hu : x+y = 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hp' : p ∣ n := (dvd_mul_right _ _).trans hd
  have hv := Nat.modEq_zero_iff_dvd.mpr ((Nat.dvd_div_iff_mul_dvd hp').mpr hd)
  have he : x ≡ y [MOD p] := by simpa using (hv.symm.add_right x).trans (h p hp hp')
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp he.symm)
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp he)

theorem PrimeCongruences.completion_bound {m : ℕ} (hm : 1 < m) (hp : p.Prime)
    (h : PrimeCongruences x y (m*p)) (hu : x+y = 1) : p ≤ m+1 := by
  have h₁ := h p hp (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel _ hp.pos] at h₁
  by_contra! hlt
  have := h₁.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem Giuga.squarefree (h : Giuga n) : Squarefree n :=
  PrimeCongruences.squarefree (x := 0) (y := 1) h.2.2 (by decide)

theorem primary_iff_numerator : PrimaryPseudoperfect n ↔ 1 < n ∧ reciprocalNumerator n + 1 = n := by
  constructor
  · rintro ⟨hn,hs,he⟩
    have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast hs.ne_zero
    apply And.intro hn
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_add,Nat.cast_one,cast_reciprocalNumerator]
    field_simp at he
    linarith
  rintro ⟨hn,he⟩
  have ht : PrimeCongruences 1 0 n := by
    intro p hp hd
    apply ((reciprocalNumerator_modEq hp hd).symm.add_right 1).trans
    rw [he]
    exact Nat.modEq_zero_iff_dvd.mpr hd
  have hs := ht.squarefree (by decide)
  refine ⟨hn,hs,?_⟩
  have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast hs.ne_zero
  have hh : (n:ℚ)*S n.primeFactors + 1 = n := by rw [← cast_reciprocalNumerator]; exact_mod_cast he
  field_simp
  linarith

theorem primary_congruences (h : PrimaryPseudoperfect n) : PrimeCongruences 1 0 n := by
  intro p hp hd
  apply ((reciprocalNumerator_modEq hp hd).symm.add_right 1).trans
  rw [(primary_iff_numerator.mp h).2]
  exact Nat.modEq_zero_iff_dvd.mpr hd

end NumberTheory
