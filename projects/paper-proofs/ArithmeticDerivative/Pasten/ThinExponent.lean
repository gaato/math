module

public import ArithmeticDerivative.Pasten.Exact
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponent control for prime powers with a small neighbouring radical

Lifting the exponent at each prime dividing the neighbour bounds the
power itself in terms of the radical. The proof needs no primitive
prime divisor theorem.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset UniqueFactorizationMonoid

variable {x q j p : ℕ}

private theorem dvd_even (h : Neighbours x q j) {m : ℕ} (hm : 2 ∣ m) :
    x ∣ (q^m)^j-1 := by
  rw [← pow_mul,mul_comm]
  apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one q (Nat.mul_dvd_mul_left j hm))
  rw [pow_mul,← one_pow 2,Nat.pow_two_sub_pow_two]
  rcases h.2.2.2 with he|he
  · rw [← he,Nat.add_sub_cancel]
    exact dvd_mul_left ..
  rw [he]
  exact dvd_mul_right ..

private theorem two_part (h : Neighbours x q j) :
    2^x.factorization 2 ≤ 2^j.factorization 2 * q^2 := by
  have ho := h.1.odd_of_ne_two (by have := h.2.1; omega)
  have hj := h.2.2.1
  have h2 : 1 < q^2 := one_lt_pow₀ h.1.one_lt (by decide)
  have h4 : 1 < (q^2)^j := one_lt_pow₀ h2 (by omega)
  have hd := (Nat.factorization_le_iff_dvd (by have := h.one_lt; omega : x ≠ 0)
    (Nat.sub_ne_zero_of_lt h4)).mpr (dvd_even h (dvd_refl 2)) 2
  have he : ((q^2)^j - 1).factorization 2 = j.factorization 2 + (q^2 - 1).factorization 2 := by
    have h₁ := Nat.multiplicity_pow_two_sub_one h.1.one_lt ho.not_two_dvd_nat
      (by omega : 2*j ≠ 0) (even_two_mul j)
    have h₂ := Nat.multiplicity_pow_two_sub_one h.1.one_lt ho.not_two_dvd_nat
      (by decide : 2 ≠ 0) (by decide)
    simp only [Nat.multiplicity_eq_factorization Nat.prime_two] at h₁ h₂
    rw [pow_mul,Nat.factorization_mul (by decide) (by omega), add_apply] at h₁
    omega
  rw [he] at hd
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.ordProj_le _ (Nat.sub_ne_zero_of_lt h2)).trans
    (Nat.sub_le ..))

/-- An odd prime power dividing u²−1 lies on one side. The larger
side u+1 is even, so the prime power is at most u. -/
private theorem odd_part_sq (hp : p.Prime) (hp₂ : p ≠ 2) {u : ℕ}
    (hu : 1 < u) (ho : Odd u) : p^((u^2-1).factorization p) ≤ u := by
  let k := (u^2-1).factorization p
  have hd : p^k ∣ (u+1)*(u-1) := by
    rw [← Nat.pow_two_sub_pow_two,one_pow]
    exact Nat.ordProj_dvd _ _
  by_cases hh : p ∣ u-1
  · have hn : ¬p ∣ u+1 := by
      intro he
      have : p ∣ 2 := by simpa [show u+1-(u-1) = 2 by omega] using Nat.dvd_sub he hh
      exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have := (hp.coprime_iff_not_dvd.mpr hn).pow_left k
    exact (Nat.le_of_dvd (by omega) (this.dvd_of_dvd_mul_left hd)).trans (Nat.sub_le ..)
  have h₁ := (hp.coprime_iff_not_dvd.mpr hh).pow_left k
  have hd' := h₁.dvd_of_dvd_mul_right hd
  have hc := ((Nat.coprime_primes Nat.prime_two hp).mpr hp₂.symm).pow_right k
  obtain ⟨a,ha⟩ := ho
  have := Nat.le_of_dvd (Nat.succ_pos u) (hc.mul_dvd_of_dvd_of_dvd (by omega) hd')
  change p^k ≤ u
  omega

private theorem odd_part (h : Neighbours x q j) (hp' : p ∈ x.primeFactors.erase 2) :
    p^x.factorization p ≤ p^j.factorization p * q^((p-1)/2) := by
  obtain ⟨hp₂,hp'⟩ := mem_erase.mp hp'
  obtain ⟨hp,hd,hx⟩ := Nat.mem_primeFactors.mp hp'
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hp₂
  have hv := Nat.odd_iff.mp ho
  have hq := h.1.odd_of_ne_two (by have := h.2.1; omega)
  have hj := h.2.2.1
  have hc : p.Coprime q := (h.coprime.of_dvd_left hd).of_dvd_right
    (dvd_pow_self q (by omega : j ≠ 0))
  have h₁ : 1 < q^(p-1) := one_lt_pow₀ h.1.one_lt (by have := hp.two_le; omega)
  have h₂ : p ∣ q^(p-1)-1 := by
    apply (Nat.modEq_iff_dvd' h₁.le).mp
    rw [← Nat.totient_prime hp]
    exact (Nat.ModEq.pow_totient hc.symm).symm
  have h₃ : ¬p ∣ q^(p-1) := hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  have hl := Nat.multiplicity_pow_sub_pow ho h₁ h₂ h₃ (by omega : j ≠ 0)
  simp only [one_pow,Nat.multiplicity_eq_factorization hp] at hl
  have hf := Nat.sub_ne_zero_of_lt (one_lt_pow₀ h₁ (by omega : j ≠ 0))
  have hval := (Nat.factorization_le_iff_dvd hx hf).mpr (dvd_even h (by omega)) p
  rw [hl,add_comm] at hval
  refine (Nat.pow_le_pow_right hp.pos hval).trans ?_
  rw [pow_add]
  apply Nat.mul_le_mul_left
  have hm : 1 < q^((p-1)/2) := one_lt_pow₀ h.1.one_lt (by have := hp.two_le; omega)
  have ht := odd_part_sq hp hp₂ hm hq.pow
  rwa [← pow_mul,show (p-1)/2 * 2 = p-1 by omega] at ht

private theorem parts_le (s : Finset ℕ) (hj : 0 < j) :
    ∏ p ∈ s, p^j.factorization p ≤ j := by
  apply Nat.le_of_dvd hj
  apply (prod_dvd_prod_of_subset s (s ∪ j.primeFactors)
    (fun p => p^j.factorization p) subset_union_left).trans
  have he : ∏ p ∈ j.primeFactors, p^j.factorization p =
      ∏ p ∈ s ∪ j.primeFactors, p^j.factorization p := by
    apply prod_subset subset_union_right
    intro p _ hp
    have hz : j.factorization p = 0 := by
      rwa [← not_ne_iff,← Finsupp.mem_support_iff,Nat.support_factorization]
    rw [hz,pow_zero]
  rw [← he,← Nat.prod_primeFactors_pow_factorization hj.ne']

private theorem sum_halves {s : Finset ℕ} (hs : ∀ p ∈ s, 1 ≤ p) :
    2 * (∑ p ∈ s, (p-1)/2) + 1 ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have h := hs p (mem_insert_self ..)
    have hi := ih fun a ha => hs _ (mem_insert_of_mem ha)
    have ht := Nat.mul_le_mul_left p hi
    have hn := Nat.mul_le_mul_right (2 * ∑ a ∈ s, (a-1)/2) h
    nlinarith [show 2*((p-1)/2) + 1 ≤ p by omega]

private theorem neighbour_size (h : Neighbours x q j) :
    ∃ k : ℕ, 2 ≤ k ∧ 4*k ≤ radical x + 6 ∧ x ≤ j*q^k := by
  let s := x.primeFactors.erase 2
  have hj := h.2.2.1
  refine ⟨2 + ∑ p ∈ s, (p-1)/2,Nat.le_add_right ..,?_,?_⟩
  · have he : radical x = 2 * ∏ p ∈ s, p := by
      rw [Nat.radical_eq_prod_primeFactors,← mul_prod_erase _ _ h.even]
    have := sum_halves (s := s) fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
    omega
  have hp := parts_le x.primeFactors (show 0 < j by omega)
  rw [← mul_prod_erase _ _ h.even] at hp
  calc
    x = 2^x.factorization 2 * ∏ p ∈ s, p^x.factorization p := by
      have he := Nat.prod_primeFactors_pow_factorization (by have := h.one_lt; omega : x ≠ 0)
      rw [← mul_prod_erase _ _ h.even] at he
      exact he
    _ ≤ 2^j.factorization 2 * q^2 *
        ∏ p ∈ s, (p^j.factorization p * q^((p-1)/2)) :=
      Nat.mul_le_mul (two_part h) (prod_le_prod fun _ hp => odd_part h hp)
    _ = (2^j.factorization 2 * ∏ p ∈ s, p^j.factorization p) *
        q^(2 + ∑ p ∈ s, (p-1)/2) := by
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hp

/-- An elementary alternative to a primitive-divisor argument in the
thin case. The loss of five allows a uniform treatment of the two signs. -/
theorem Neighbours.thin_exponent (h : Neighbours x q j) (hj : 4 ≤ j) (hr : radical x < q) :
    4*j ≤ q + 5 := by
  obtain ⟨k,hk₂,hk,hx⟩ := neighbour_size h
  by_cases he : j ≤ k
  · omega
  have ho := h.2.2.2
  have hq := h.2.1
  have hm : q^(j-k) ≤ j := by
    by_contra! hg
    have ht := Nat.mul_le_mul_right (q^k) hg
    rw [Nat.pow_sub_mul_pow q (by omega),Nat.succ_mul] at ht
    have ht' := Nat.le_pow (a := q) (show 0 < k by omega)
    omega
  have hlow : q + 3*(j-k-1) ≤ q^(j-k) := by
    calc
      _ ≤ q * ((j-k-1)+1) := by
        have := Nat.mul_le_mul_right (j-k-1) hq
        rw [mul_add,mul_one]
        omega
      _ ≤ q * q^(j-k-1) := Nat.mul_le_mul_left q (Nat.lt_pow_self h.1.one_lt)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  omega

end ArithmeticDerivative.Pasten
