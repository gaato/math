module

public import ArithmeticDerivative.Pasten.Content
import Mathlib.Tactic.Linarith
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

/-- The coefficient of the weight at two. -/
def pivot (x : ℕ) := x.factorization 2 * (x/2)

def oddOrder (x : ℕ) := ∑ p ∈ x.primeFactors.erase 2, x.factorization p

/-- Each odd prime can pass multiples of its modulus to a smaller prime
with a sufficiently small exponent. -/
def ReductionSteps (x B : ℕ) : Prop :=
  ∀ p ∈ x.primeFactors.erase 2, ∃ r ∈ x.primeFactors, r < p ∧
    x.factorization r ≤ x.factorization 2 ∧ x.factorization r * p / 2 ≤ B

theorem ReductionSteps.at_two (h₂ : 2 ∈ x.primeFactors)
    (hodd : ∀ p ∈ x.primeFactors.erase 2, x.factorization 2*p/2 ≤ B) :
    ReductionSteps x B := by
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).two_le
  exact ⟨2,h₂,lt_of_le_of_ne h (mem_erase.mp hp).1.symm,le_rfl,hodd p hp⟩

private theorem cross_coeff {r : ℕ} (hr : r ∈ x.primeFactors) (hp : p ∈ x.primeFactors) :
    (x.factorization p * (x/p)) * (x.factorization r * p) =
      (x.factorization r * (x/r)) * (r*x.factorization p) := by
  calc
    _ = x.factorization p * x.factorization r * (x/p * p) := by ring
    _ = x.factorization p * x.factorization r * (x/r * r) := by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp),
        Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hr)]
    _ = _ := by ring

private theorem balanced (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (a.bmod m).natAbs ≤ m / 2 := by
  have := Int.le_bmod (x := a) hm
  have := Int.bmod_le (x := a) hm
  omega

/-- A transfer changes only the current digit and one strictly smaller digit. -/
private theorem reduce_one {r : ℕ} (hr : r ∈ x.primeFactors) (hp : p ∈ x.primeFactors)
    (hrp : r < p) (g : ℕ → ℤ) :
    ∃ f, deriv f x = deriv g x ∧ (f p).natAbs ≤ x.factorization r*p/2 ∧
      ∀ i, p < i → f i = g i := by
  let m := x.factorization r*p
  let k := (g p).bdiv m
  let f (i : ℕ) := g i - (if i = p then (m:ℤ)*k else 0) +
    (if i = r then (↑(r*x.factorization p:ℕ):ℤ)*k else 0)
  have hm : 0 < m := Nat.mul_pos
    ((Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hr).2.2 (Nat.dvd_of_mem_primeFactors hr))
    (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨f,?_,?_,fun i hi => by simp [f,hi.ne',(hrp.trans hi).ne']⟩
  · have h : coeff x p * (m:ℤ) = coeff x r * (↑(r*x.factorization p:ℕ):ℤ) := by
      rw [coeff,coeff,← Nat.cast_mul,← Nat.cast_mul,cross_coeff hr hp]
    simp only [deriv,f,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
      sum_ite_eq',ite_eq_left hp,ite_eq_left hr,← mul_assoc,h,sub_add_cancel]
  have he : f p = (g p).bmod m := by
    simp only [f,ite_true,ite_eq_right hrp.ne',add_zero]
    exact (eq_sub_iff_add_eq.mpr (Int.bmod_add_bdiv (g p) m)).symm
  rw [he]
  exact balanced _ hm

private theorem reduce_odd (g : ℕ → ℤ) (hs : ReductionSteps x B) :
    ∃ f, deriv f x = deriv g x ∧ ∀ p ∈ x.primeFactors.erase 2,
      (f p).natAbs ≤ B ∧ (f p).natAbs ≤ x.factorization 2*p/2 := by
  have aux (k : ℕ) (hk : k ≤ x+1) :
      ∃ f, deriv f x = deriv g x ∧ ∀ p ∈ x.primeFactors.erase 2, k ≤ p →
        (f p).natAbs ≤ B ∧ (f p).natAbs ≤ x.factorization 2*p/2 := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨g,rfl,fun p hp h => ?_⟩
      have := Nat.le_of_mem_primeFactors (mem_erase.mp hp).2
      omega
    | of_succ i _ ih =>
      obtain ⟨f,hf,hi⟩ := ih
      by_cases h : i ∈ x.primeFactors.erase 2
      · obtain ⟨r,hr,hrp,h₂,hb⟩ := hs i h
        obtain ⟨f',he,hm,hf'⟩ := reduce_one hr (mem_erase.mp h).2 hrp f
        refine ⟨f',he.trans hf,fun p hp hle => ?_⟩
        rcases hle.eq_or_lt with rfl | hlt
        · exact ⟨hm.trans hb,hm.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂))⟩
        rw [hf' p hlt]
        exact hi p hp hlt
      exact ⟨f,hf,fun p hp hle => hi p hp (lt_of_le_of_ne hle (fun he => h (he ▸ hp)))⟩
  obtain ⟨f,he,hf⟩ := aux 0 (Nat.zero_le _)
  exact ⟨f,he,fun p hp => hf p hp (Nat.zero_le _)⟩

/-- Descending transfers leave the weight at two bounded by the total
value and the sum of the exponents at odd primes. -/
theorem reduced_witness_via (h₂ : 2 ∈ x.primeFactors) {v : ℤ}
    (hv : content x ∣ v.natAbs) (hs : ReductionSteps x B)
    (heven : v.natAbs + pivot x * oddOrder x ≤ pivot x * B) :
    ∃ f, (∀ p, (f p).natAbs ≤ B) ∧ deriv f x = v := by
  obtain ⟨g,hg⟩ := (attainable x v).mpr hv
  obtain ⟨f,hf,hb⟩ := reduce_odd g hs
  let S := x.primeFactors.erase 2
  let L := ∑ p ∈ S, coeff x p * f p
  have hl : L.natAbs ≤ pivot x * oddOrder x := by
    unfold oddOrder
    rw [mul_sum]
    apply (Int.natAbs_sum_le S _).trans
    refine sum_le_sum fun p hp => ?_
    rw [coeff,Int.natAbs_mul,Int.natAbs_natCast]
    have := (hb p hp).2
    have hh := Nat.mul_le_mul_left (x.factorization p * (x/p))
      (show 2 * (f p).natAbs ≤ x.factorization 2*p by omega)
    rw [cross_coeff h₂ (mem_erase.mp hp).2] at hh
    unfold pivot
    linarith
  have hu : (f 2).natAbs ≤ B := by
    have he : v - L = (pivot x:ℤ) * f 2 := by
      rw [← hg,← hf,deriv,← add_sum_erase _ _ h₂,add_sub_cancel_right]
      rfl
    have h := Int.natAbs_sub_le v L
    rw [he,Int.natAbs_mul,Int.natAbs_natCast] at h
    exact Nat.le_of_mul_le_mul_left (h.trans ((Nat.add_le_add_left hl _).trans heven))
      (Int.natCast_pos.mp (coeff_pos h₂))
  refine ⟨fun p => if p ∈ x.primeFactors then f p else 0,?_,?_⟩
  · intro p
    by_cases hp : p ∈ x.primeFactors
    · simp only [ite_eq_left hp]
      by_cases he : p = 2
      · exact he.symm ▸ hu
      exact (hb p (mem_erase.mpr ⟨he,hp⟩)).1
    simp [hp]
  exact (deriv_on (dvd_refl x) (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h₂).2.2)
    (fun _ hp => ite_eq_left hp)).trans (hf.trans hg)

/-- Reducing every odd coordinate directly against two suffices
when all the resulting half-moduli fit within B. -/
theorem reduced_witness (h₂ : 2 ∈ x.primeFactors) {v : ℤ}
    (hv : content x ∣ v.natAbs)
    (hodd : ∀ p ∈ x.primeFactors.erase 2, x.factorization 2*p/2 ≤ B)
    (heven : v.natAbs + pivot x * oddOrder x ≤ pivot x * B) :
    ∃ f, (∀ p, (f p).natAbs ≤ B) ∧ deriv f x = v :=
  reduced_witness_via h₂ hv (.at_two h₂ hodd) heven

end ArithmeticDerivative.Pasten
