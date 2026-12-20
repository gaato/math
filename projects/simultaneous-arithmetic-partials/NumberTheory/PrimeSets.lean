module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Cast.Order

/-!
# Finite sets of primes and their reciprocal sums
-/

@[expose] public section
namespace NumberTheory

def PrimeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

def S (s : Finset ℕ) : ℚ := ∑ p ∈ s, (1 : ℚ) / p

/-- No disjointness or nonemptiness assumption is needed. -/
def ReciprocalPair (s t : Finset ℕ) : Prop := PrimeSet s ∧ PrimeSet t ∧ S s * S t = 1

def HasReciprocalPair : Prop := ∃ s t, ReciprocalPair s t

theorem primeSet_factors (n : ℕ) : PrimeSet n.primeFactors :=
  fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem PrimeSet.squarefree_prod {s : Finset ℕ} (hs : PrimeSet s) :
    Squarefree (∏ p ∈ s, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [Nat.primeFactors_prod hs] at h

open Finset in
theorem split_largest {n : ℕ} (hn : 1 < n) : ∃ b p : ℕ,
    p.Prime ∧ 0 < b ∧ (∀ q : ℕ, q.Prime → q ∣ b → q ≤ p) ∧ n = b*p := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hs : n.primeFactors.Nonempty := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,hn0⟩⟩
  let p := n.primeFactors.max' hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (max'_mem n.primeFactors hs)
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,p,hp,?_,?_,hb.trans (mul_comm ..)⟩
  · by_contra! h
    have : b = 0 := by omega
    simp [this] at hb
    contradiction
  intro r hr hd
  exact le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr,by rw [hb]; exact dvd_mul_of_dvd_right hd _,hn0⟩)

end NumberTheory
