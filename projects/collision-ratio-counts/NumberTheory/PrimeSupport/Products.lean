module

public import NumberTheory.PrimeSets
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Divisibility by a product of distinct prime powers
-/

@[expose] public section
namespace NumberTheory.PrimeSupport

open Finset

variable {n : ℕ}

theorem prime_product_dvd {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p^e p ∣ n ↔ ∀ p ∈ s, p^e p ∣ n := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun p => p^e p) hp) h, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro h
    rw [prod_insert hp]
    have hc : (p^e p).Coprime (∏ q ∈ s, q^e q) := Nat.Coprime.prod_right fun q hq =>
      Nat.coprime_pow_primes _ _ (hs _ (mem_insert_self ..)) (hs q (mem_insert_of_mem hq))
        (fun he => hp (he.symm ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
      (ih (fun q hq => hs q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq)))

theorem dvd_iff_primeFactors {d : ℕ} (hd : d ≠ 0) :
    d ∣ n ↔ ∀ p ∈ d.primeFactors, p^d.factorization p ∣ n := by
  have he := Nat.prod_factorization_pow_eq_self hd
  rw [Finsupp.prod,Nat.support_factorization] at he
  rw [← prime_product_dvd (fun p => d.factorization p) (fun _ => Nat.prime_of_mem_primeFactors), he]

end NumberTheory.PrimeSupport
