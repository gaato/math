module

public import ArithmeticDerivative.Pasten.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded representatives for a weighted derivative
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

variable {x p B : ℕ}

/-- Reduce each odd coordinate modulo p v₂(x), absorbing the discarded
multiple in the weight at two. -/
def pivot (x : ℕ) := x.factorization 2 * (x/2)

def oddOrder (x : ℕ) := ∑ p ∈ x.primeFactors.erase 2, x.factorization p

private theorem cross_coeff (h₂ : 2 ∈ x.primeFactors) (hp : p ∈ x.primeFactors) :
    (x.factorization p * (x/p)) * (x.factorization 2 * p) = pivot x * (2*x.factorization p) := by
  have h₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
  have h₂' := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h₂)
  unfold pivot
  calc
    _ = x.factorization p * x.factorization 2 * (x/p * p) := by ring
    _ = x.factorization p * x.factorization 2 * (x/2 * 2) := by rw [h₁,h₂']
    _ = _ := by ring

private theorem balanced (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (a.bmod m).natAbs ≤ m / 2 := by
  have := Int.le_bmod (x := a) hm
  have := Int.bmod_le (x := a) hm
  omega

private theorem reduce_one (h₂ : 2 ∈ x.primeFactors) (hp : p ∈ x.primeFactors) (a : ℤ) :
    let b := a.bmod (x.factorization 2*p)
    (pivot x:ℤ) ∣ coeff x p * a - coeff x p * b ∧
    b.natAbs ≤ x.factorization 2*p/2 ∧
    (coeff x p * b).natAbs ≤ pivot x * x.factorization p := by
  have h₁ := Nat.prime_two.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h₂).2.2
    (Nat.dvd_of_mem_primeFactors h₂)
  have h := Nat.mul_pos h₁ (Nat.prime_of_mem_primeFactors hp).pos
  have hb := balanced a h
  refine ⟨?_,hb,?_⟩
  · rw [← mul_sub,show a - a.bmod (x.factorization 2*p) =
        (↑(x.factorization 2*p:ℕ):ℤ) * a.bdiv (x.factorization 2*p) by
        linarith only [Int.bmod_add_bdiv a (x.factorization 2*p)],← mul_assoc,coeff,
        ← Nat.cast_mul,cross_coeff h₂ hp,Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  rw [coeff,Int.natAbs_mul,Int.natAbs_natCast]
  have hh := Nat.mul_le_mul_left (x.factorization p * (x/p))
    (show 2 * (a.bmod (x.factorization 2*p)).natAbs ≤ x.factorization 2*p by omega)
  rw [cross_coeff h₂ hp] at hh
  linarith

/-- A one-coordinate lattice reduction with an explicit sup-norm bound.
There is no restriction on the signs of the integer weights. -/
theorem reduced_witness (h₂ : 2 ∈ x.primeFactors) {v : ℤ}
    (hv : content x ∣ v.natAbs)
    (hodd : ∀ p ∈ x.primeFactors.erase 2, x.factorization 2*p/2 ≤ B)
    (heven : v.natAbs + pivot x * oddOrder x ≤ pivot x * B) :
    ∃ f, (∀ p, (f p).natAbs ≤ B) ∧ deriv f x = v := by
  obtain ⟨g,rfl⟩ := (attainable x v).mpr hv
  let S := x.primeFactors.erase 2
  let b (p : ℕ) := (g p).bmod (x.factorization 2*p)
  let L := ∑ p ∈ S, coeff x p * b p
  have hd : (pivot x:ℤ) ∣ deriv g x - L := by
    rw [deriv,← add_sum_erase _ _ h₂,add_sub_assoc]
    apply dvd_add (dvd_mul_right ..)
    unfold L
    rw [← sum_sub_distrib]
    exact Finset.dvd_sum (fun p hp => (reduce_one h₂ (mem_erase.mp hp).2 (g p)).1)
  obtain ⟨u,hu⟩ := hd
  have hl : L.natAbs ≤ pivot x * oddOrder x := by
    unfold oddOrder
    rw [mul_sum]
    apply (Int.natAbs_sum_le S _).trans
    exact sum_le_sum fun p hp => (reduce_one h₂ (mem_erase.mp hp).2 (g p)).2.2
  have hpiv : 0 < pivot x := Int.natCast_pos.mp (coeff_pos h₂)
  have hub : u.natAbs ≤ B := by
    have h := Int.natAbs_sub_le (deriv g x) L
    rw [hu,Int.natAbs_mul,Int.natAbs_natCast] at h
    exact Nat.le_of_mul_le_mul_left (h.trans ((Nat.add_le_add_left hl _).trans heven)) hpiv
  let f (p : ℕ) := if p = 2 then u else if p ∈ S then b p else 0
  refine ⟨f,?_,?_⟩
  · intro p
    by_cases hp : p = 2
    · simpa [f,hp] using hub
    by_cases hs : p ∈ S
    · simp only [f,ite_eq_right hp,ite_eq_left hs]
      exact (reduce_one h₂ (mem_erase.mp hs).2 (g p)).2.1.trans (hodd p hs)
    simp [f,hp,hs]
  have he : ∑ p ∈ S, coeff x p * f p = L := by
    exact sum_congr rfl fun p hp => by rw [show f p = b p by simp [f,(mem_erase.mp hp).1,hp]]
  rw [deriv,← add_sum_erase _ _ h₂,he,show f 2 = u by simp [f]]
  exact (eq_sub_iff_add_eq.mp hu.symm)

end ArithmeticDerivative.Pasten
