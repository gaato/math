module

public import ArithmeticDerivative.Pasten.Exact
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing the odd digits down at a neighbour below a prime square

For p dividing a half-neighbour pb = (q±1)/2, a prime divisor of b
can absorb the transfer if b is small. If b is large, use two directly.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset UniqueFactorizationMonoid

variable {x q p a b u : ℕ}

private theorem half_neighbour (h : Neighbours x q 2) (hx : x+1 = q^2)
    (hp : p ∈ x.primeFactors.erase 2) :
    ∃ b u : ℕ, x = 4*p*b*u ∧ (p*b+1 = u ∨ u+1 = p*b) ∧
      2*(p*b) ≤ q+1 ∧ q ≤ 2*(p*b)+1 := by
  obtain ⟨hn,hp⟩ := mem_erase.mp hp
  obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k,hk⟩ := h.1.odd_of_ne_two (by have := h.2.1; omega)
  have he : x = 4 * (k * (k+1)) := by rw [hk] at hx; nlinarith
  have h4 : ¬p ∣ 4 := fun hd => hn ((Nat.prime_dvd_prime_iff_eq hh Nat.prime_two).mp
    (hh.dvd_of_dvd_pow (show p ∣ 2^2 from hd)))
  rw [he,hh.dvd_mul] at hd
  rcases hh.dvd_mul.mp (hd.resolve_left h4) with h|h
  · obtain ⟨b,hb⟩ := h
    refine ⟨b,k+1,by rw [he,hb]; ring,Or.inl (by omega),by omega,by omega⟩
  obtain ⟨b,hb⟩ := h
  exact ⟨b,k,by rw [he,hb]; ring,Or.inr hb,by omega,by omega⟩

private theorem six_times (h : Neighbours x q 2) (hx : x+1 = q^2) (hq : 11 ≤ q)
    (hp : p ∈ x.primeFactors.erase 2) (hp₃ : p ≠ 3) : 6*p ≤ radical x := by
  have h₃ : 3 ∈ x.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_three,?_,(Nat.mem_primeFactors.mp h.even).2.2⟩
    have hn : ¬3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp hd
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hn ⊢
    have hm := congrArg (fun a : ℕ => a % 3) hx
    simp only [Nat.pow_mod q,Nat.add_mod x] at hm
    have := Nat.mod_lt q (by decide : 0 < 3)
    interval_cases q % 3 <;> norm_num at hm <;> omega
  obtain ⟨hp₂,hp⟩ := mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors hp
  apply Nat.le_of_dvd (Nat.radical_pos x)
  rw [Nat.radical_eq_prod_primeFactors]
  have hcp := ((Nat.coprime_primes Nat.prime_two pp).mpr hp₂.symm).mul_left
    ((Nat.coprime_primes Nat.prime_three pp).mpr hp₃.symm)
  exact hcp.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (dvd_prod_of_mem _ h.even) (dvd_prod_of_mem _ h₃)) (dvd_prod_of_mem _ hp)

private theorem cubic_bound (hb : 3 ≤ b) : 4*b*(b^2+1) < 2^(2*b+1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [show 2*(b+1)+1 = (2*b+1)+2 by ring,pow_add]
    nlinarith [Nat.mul_le_mul_right (b^2) hb]

private theorem small_factor (hx : x = 4*p*b*u) (hu : p*b+1 = u ∨ u+1 = p*b)
    (hne : x ≠ 0) (hp : p.Prime) (hb : 2 ≤ b) (hlt : b < p) :
    ∃ r ∈ x.primeFactors, r < p ∧ x.factorization r ≤ 2*b := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hl := (Nat.le_of_dvd (by omega : 0 < b) hd).trans_lt hlt
  have hu' : ¬r ∣ u := by
    intro hh
    have hv := dvd_mul_of_dvd_right hd p
    apply hr.not_dvd_one
    rcases hu with he|he
    · rw [← he] at hh
      exact (Nat.dvd_add_right hv).mp hh
    rw [← he] at hv
    exact (Nat.dvd_add_right hh).mp hv
  have hnp : ¬r ∣ p := fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  have hb₀ : b ≠ 0 := by omega
  have hu₀ : u ≠ 0 := fun h => hu' (h.symm ▸ dvd_zero _)
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨hr,?_,hne⟩,hl,?_⟩
  · rw [hx]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hp₀ := hp.pos
  rw [hx,Nat.factorization_mul (by positivity) hu₀,add_apply,
    Nat.factorization_mul (by positivity) hb₀,add_apply,
    Nat.factorization_mul (by decide) hp.ne_zero,add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu',Nat.factorization_eq_zero_of_not_dvd hnp]
  have := Nat.factorization_lt r hb₀
  have := Nat.factorization_lt (n:=4) r (by decide)
  omega

private theorem step_size (h : Neighbours x q 2) (hx : x+1 = q^2) (hq : 11 ≤ q)
    (hr : radical x < q) (hp : p ∈ x.primeFactors.erase 2) :
    ∃ r ∈ x.primeFactors, r < p ∧ x.factorization r*p ≤ q+1 := by
  obtain ⟨b,u,he,hu,hl,hh⟩ := half_neighbour h hx hp
  have hp' := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  have hp₃ : 3 ≤ p := by have := hp'.two_le; have := (mem_erase.mp hp).1; omega
  have hn := h.one_lt
  have hb : 2 ≤ b := by
    by_contra! hlt
    have hm := Nat.mul_le_mul_left p (show b ≤ 1 by omega)
    rw [mul_one] at hm
    have := six_times h hx hq hp (by omega)
    omega
  have hs : ∃ r ∈ x.primeFactors, r < p ∧ x.factorization r ≤ 2*b := by
    by_cases hlt : b < p
    · exact small_factor he hu (by omega) hp' hb hlt
    refine ⟨2,h.even,hp₃,?_⟩
    have hcp := ((Nat.coprime_primes Nat.prime_two hp').mpr (mem_erase.mp hp).1.symm).pow_left
      (x.factorization 2)
    have hd := hcp.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd x 2)
      (Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2)
    have hs := (Nat.le_of_dvd (by omega : 0 < x) hd).trans_eq
      (show x = 4*b*u*p by rw [he]; ring)
    have ht := Nat.le_of_mul_le_mul_right hs hp'.pos
    have hub : u ≤ b^2+1 := by nlinarith [Nat.mul_le_mul_right b (le_of_not_gt hlt)]
    have hr := (ht.trans (Nat.mul_le_mul_left (4*b) hub)).trans_lt (cubic_bound (by omega))
    exact Nat.le_of_not_gt (fun hgt => hr.not_ge (Nat.pow_le_pow_right (by decide) hgt))
  obtain ⟨r,hr,hrp,hv⟩ := hs
  exact ⟨r,hr,hrp,(Nat.mul_le_mul_right p hv).trans (by nlinarith)⟩

private theorem square_digit (h : Neighbours x q 2) (hx : x+1 = q^2)
    (hr : radical x < q) : q+1 ≤ 2 * minDigit x (powerCoeff q 2) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.radical_pos x)
  nlinarith only [hx,h.minDigit_bound,Nat.mul_le_mul_right (q+1) hr]

private theorem steps (h : Neighbours x q 2) (hx : x+1 = q^2) (hq : 11 ≤ q)
    (hr : radical x < q) :
    ReductionSteps x (minDigit x (powerCoeff q 2)) := by
  have hd := square_digit h hx hr
  intro p hp
  obtain ⟨r,hr,hl,hv⟩ := step_size h hx hq hr hp
  by_cases he : x.factorization r ≤ x.factorization 2
  · exact ⟨r,hr,hl,he,by omega⟩
  have := Nat.mul_le_mul_right p (le_of_not_ge he)
  have := (Nat.prime_of_mem_primeFactors hr).two_le
  exact ⟨2,h.even,by omega,le_rfl,by omega⟩

private theorem square_order (h : Neighbours x q 2) (hx : x+1 = q^2)
    (hq : 11 ≤ q) (hv : 3 ≤ x.factorization 2) : 8*oddOrder x ≤ 3*(q+1) := by
  by_cases hs : oddOrder x ≤ 4
  · omega
  have hpow : 8 * 3^oddOrder x ≤ x := by
    apply le_trans _ (Nat.prod_primeFactors_pow_factorization
      (by have := h.one_lt; omega : x ≠ 0)).ge
    rw [← mul_prod_erase _ _ h.even,oddOrder,← prod_pow_eq_pow_sum]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
    apply prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).two_le
    have := (mem_erase.mp hp).1
    exact Nat.pow_le_pow_left (by omega) _
  have hstep (n : ℕ) (hn : 5 ≤ n) : (8*n)^2 ≤ 9*8*3^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 3 n]; nlinarith
  have := hstep (oddOrder x) (by omega)
  nlinarith

private theorem square_slack (h : Neighbours x q 2) (hx : x+1 = q^2) (hq : 11 ≤ q)
    (hr : radical x < q) :
    powerCoeff q 2 * minDigit x (powerCoeff q 2) + pivot x * oddOrder x ≤
      pivot x * minDigit x (powerCoeff q 2) := by
  have hv : 3 ≤ x.factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mem_primeFactors.mp h.even).2.2).mp
    rw [show x = q^2-1 by omega]
    exact Nat.eight_dvd_sq_sub_one_of_odd (h.1.odd_of_ne_two (by omega))
  have hp : 4 * powerCoeff q 2 ≤ pivot x := by
    have hv' := Nat.mul_le_mul_right (x/2) hv
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h.even)
    rw [show powerCoeff q 2 = 2*q by simp [powerCoeff],pivot]
    nlinarith
  have hd := square_digit h hx hr
  have ho := square_order h hx hq hv
  have ht : 4*oddOrder x ≤ 3 * minDigit x (powerCoeff q 2) := by omega
  linarith only [Nat.mul_le_mul_left (pivot x) ht,
    Nat.mul_le_mul_right (minDigit x (powerCoeff q 2)) hp]

/-- The lower square neighbour may require transfers through odd primes. -/
theorem Neighbours.exact_of_square_minus (h : Neighbours x q 2)
    (ha : 0 < a) (hb : 0 < b) (t : Layout a b x (q^2) 1)
    (hx : x+1 = q^2) (hr : radical x < q) :
    energy a b = ↑(minDigit x (powerCoeff q 2)) := by
  by_cases hq : 11 ≤ q
  · exact h.exact_via ha hb t (steps h hx hq hr) (square_slack h hx hq hr)
  have hp := h.1
  have ho := h.2.1
  rw [Nat.radical_eq_prod_primeFactors] at hr
  have he : x = q^2 - 1 := by omega
  subst x
  interval_cases q <;> first
    | exact absurd hp (by decide)
    | exact absurd hr (by decide +kernel)
    | exact h.exact ha hb t (by decide +kernel) (by decide +kernel)

end ArithmeticDerivative.Pasten
