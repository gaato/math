module

public import NumberTheory.PrimeSets
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Cast.Field

/-!
# Clearing the denominator of a sum of prime reciprocals
-/

@[expose] public section
namespace NumberTheory

open Finset

/-- The numerator with common denominator n, in lowest terms when n is squarefree. -/
def reciprocalNumerator (n : ℕ) := ∑ p ∈ n.primeFactors, n/p

theorem cast_reciprocalNumerator (n : ℕ) : (reciprocalNumerator n : ℚ) = n * S n.primeFactors := by
  rw [reciprocalNumerator,Nat.cast_sum,S,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp)
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p:ℚ) ≠ 0),mul_one_div]

theorem reciprocalNumerator_modEq {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    reciprocalNumerator n ≡ n/p [MOD p] := by
  by_cases hn : n = 0
  · simp [reciprocalNumerator,hn,Nat.ModEq]
  have hm := hp.mem_primeFactors hd hn
  unfold reciprocalNumerator
  rw [← add_sum_erase _ (fun r => n/r) hm]
  have h : p ∣ ∑ r ∈ n.primeFactors.erase p, n/r := by
    apply dvd_sum
    intro r hr
    obtain ⟨hne,hmem⟩ := mem_erase.mp hr
    have hr' := Nat.dvd_of_mem_primeFactors hmem
    apply (Nat.dvd_div_iff_mul_dvd hr').mpr
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hmem) hp).mpr hne
      ).mul_dvd_of_dvd_of_dvd hr' hd
  simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_left (n/p)

theorem coprime_reciprocalNumerator {n : ℕ} (hs : Squarefree n) : n.Coprime (reciprocalNumerator n) := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  have hi := ((reciprocalNumerator_modEq hp hd).dvd_iff (dvd_refl p)).mp he
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_div_iff_mul_dvd hd).mp hi)

variable {p n x y : ℕ}
theorem PrimeSet.modEq_iff {s : Finset ℕ} (hs : PrimeSet s) :
    x ≡ y [MOD ∏ p ∈ s, p] ↔ ∀ p ∈ s, x ≡ y [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hp ih =>
    have hq := hs p (mem_insert_self ..)
    have ht : PrimeSet s := fun q h => hs q (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hq (ht q h)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul hc,ih ht,forall_mem_insert]

theorem squarefree_modEq (hn : Squarefree n) :
    x ≡ y [MOD n] ↔ ∀ p : ℕ, p.Prime → p ∣ n → x ≡ y [MOD p] := by
  have h := (primeSet_factors n).modEq_iff (x := x) (y := y)
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  rw [h]
  simp [Nat.mem_primeFactors,hn.ne_zero]

theorem PrimeSet.scaled_prod {s : Finset ℕ} (h : PrimeSet s) :
    (reciprocalNumerator (∏ p ∈ s, p) : ℚ) = (∏ p ∈ s, p : ℕ) * S s := by
  rw [cast_reciprocalNumerator, Nat.primeFactors_prod h]

variable {m p q : ℕ}

/-- The numerator after inserting a new prime into the set of divisors. -/
theorem reciprocalNumerator_mul_prime (hm : 0 < m) (hp : p.Prime) (hc : m.Coprime p) :
    reciprocalNumerator (m*p) = reciprocalNumerator m * p + m := by
  have h : p ∉ m.primeFactors :=
    fun h => hp.coprime_iff_not_dvd.mp hc.symm (Nat.dvd_of_mem_primeFactors h)
  rw [reciprocalNumerator,reciprocalNumerator,Nat.primeFactors_mul hm.ne' hp.ne_zero,
      hp.primeFactors,union_comm, singleton_union,sum_insert h,Nat.mul_div_cancel _ hp.pos,
      sum_mul,add_comm]
  congr 1
  exact sum_congr rfl fun r hr => Nat.mul_div_right_comm (Nat.dvd_of_mem_primeFactors hr) _

end NumberTheory
