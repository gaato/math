module

public import ArithmeticDerivative.Pasten.Imbalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact minimum immediately above an odd prime square
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

variable {x q : ℕ}

/-- The derivative value group absorbs at most one copy of each prime. -/
theorem le_radical_mul_content (hx : 1 < x) : x ≤ radical x * content x := by
  obtain ⟨f,hf⟩ := (attainable x (content x)).mpr (by simp)
  have hd := dvd_radical_deriv x f
  rw [hf,← Nat.cast_mul,Int.natCast_dvd_natCast] at hd
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos x) (content_pos hx)) hd

private theorem odd_factor {p : ℕ} (hx : q^2+1 = x) (hp : p ∈ x.primeFactors.erase 2) :
    5 ≤ p := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have h3 : p ≠ 3 := by
    rintro rfl
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [← hx,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod] at hd
    have := Nat.mod_lt q (by decide : 0 < 3)
    interval_cases q % 3 <;> contradiction
  have := prime.eq_two_or_odd
  have := prime.two_le
  omega

/-- At least a factor of five for each odd prime counted with multiplicity. -/
private theorem order_cost (h : Neighbours x q 2) (hx : q^2+1 = x)
    (hv : x.factorization 2 = 1) (hq : 19 ≤ q) :
    5 * oddOrder x + 4 ≤ q := by
  by_cases hs : oddOrder x ≤ 3
  · omega
  have hpow : 2 * 5^oddOrder x ≤ x := by
    apply le_trans _ (Nat.prod_primeFactors_pow_factorization
      (by have := h.one_lt; omega : x ≠ 0)).ge
    rw [← mul_prod_erase _ _ h.even,hv,pow_one,oddOrder,← prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (prod_le_prod fun p hp => Nat.pow_le_pow_left (odd_factor hx hp) _)
  have hstep (n : ℕ) (hn : 4 ≤ n) : (5*n+4)^2 < 2*5^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 5 n]
      nlinarith
  have := hstep (oddOrder x) (by omega)
  nlinarith

/-- A prime dividing the content is odd. Every other odd prime then
costs a factor of at least ten in the radical. -/
private theorem odd_weight (h : Neighbours x q 2) (hx : q^2+1 = x)
    (hg : content x ∣ x/2) (half : Odd (x/2)) (hd : 1 < content x)
    (hr : radical x ≤ 20 * content x) {p : ℕ} (hp : p ∈ x.primeFactors.erase 2) :
    p / 2 ≤ content x := by
  obtain ⟨r,hprime,hdvd⟩ := Nat.exists_prime_and_dvd hd.ne'
  by_cases he : p = r
  · have := Nat.le_of_dvd (content_pos h.one_lt) hdvd
    omega
  have hr₂ : r ≠ 2 := fun he => half.not_two_dvd_nat ((he ▸ hdvd : 2 ∣ content x).trans hg)
  have hrx : r ∈ x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hprime,(hdvd.trans hg).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h.even)),
      (Nat.mem_primeFactors.mp h.even).2.2⟩
  have h5 := odd_factor hx (mem_erase.mpr ⟨hr₂,hrx⟩)
  obtain ⟨hp₂,hp⟩ := mem_erase.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hdiv : 2*(r*p) ∣ radical x := by
    rw [Nat.radical_eq_prod_primeFactors]
    have h2r := (Nat.coprime_primes Nat.prime_two hprime).mpr hr₂.symm
    have h2p := (Nat.coprime_primes Nat.prime_two hp').mpr hp₂.symm
    have hrp := (Nat.coprime_primes hprime hp').mpr (Ne.symm he)
    exact (h2r.mul_right h2p).mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem _ h.even)
      (hrp.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem _ hrx) (dvd_prod_of_mem _ hp))
  have := Nat.le_of_dvd (Nat.radical_pos x) hdiv
  have := Nat.mul_le_mul_right p h5
  omega

private theorem square_pivot (h : Neighbours x q 2) (hx : q^2+1 = x)
    (hr : radical x ^ 2 ≤ 20 * x) (hq₀ : 5 ≤ q) (hv : x.factorization 2 = 1)
    (hp : 2 * pivot x = x) (hd : q < 5*content x) :
    powerCoeff q 2 * content x + pivot x * oddOrder x ≤ pivot x * content x := by
  by_cases hq : 19 ≤ q
  · have ho := order_cost h hx hv hq
    have hcost : q * oddOrder x + 4 * content x ≤ q * content x := by
      linarith only [Nat.mul_le_mul_right (oddOrder x) hd.le, Nat.mul_le_mul_right (content x) ho]
    apply Nat.le_of_mul_le_mul_left _ h.1.pos
    rw [show powerCoeff q 2 = 2*q by simp [powerCoeff]]
    linarith only [Nat.mul_le_mul_left (pivot x) hcost,
      Nat.mul_le_mul_right (content x) (show q^2 ≤ 2 * pivot x by omega)]
  subst x
  have small : q = 7 := by
    have prime := h.1
    rw [Nat.radical_eq_prod_primeFactors] at hr
    interval_cases q <;> first
    | rfl
    | exact absurd prime (by decide)
    | exact absurd hr (by decide +kernel)
  subst q
  decide +kernel

/-- Both placements of the unit summand give the same forced digit. -/
theorem Neighbours.exact_of_square_plus {a b : ℕ} (h : Neighbours x q 2)
    (ha : 0 < a) (hb : 0 < b) (t : Layout a b x (q^2) 1)
    (hx : x = q^2+1) (hq₀ : 5 ≤ q) (hr : radical x ^ 2 ≤ 20*x) :
    energy a b = ↑(minDigit x (powerCoeff q 2)) ∧ minDigit x (powerCoeff q 2) = content x := by
  have hq := h.1
  have half : Odd (x/2) := by
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
    refine ⟨k^2+k, ?_⟩
    rw [hx,hk,show (2*k+1)^2+1 = 2*(2*(k^2+k)+1) by ring]
    omega
  have hv : x.factorization 2 = 1 := by
    have h₂ := Nat.dvd_of_mem_primeFactors h.even
    have := Nat.prime_two.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h.even).2.2 h₂
    by_contra hne
    have hd : 2^2 ∣ x := Nat.pow_dvd_of_le_of_pow_dvd (by omega) (Nat.ordProj_dvd x 2)
    exact half.not_two_dvd_nat (by omega)
  have hg : content x ∣ x/2 := by
    have hd := Int.natAbs_dvd_natAbs.mpr (gcd_dvd (f := coeff x) h.even)
    simpa only [content, coeff, hv, one_mul, Int.natAbs_natCast] using hd
  have he : minDigit x (powerCoeff q 2) = content x := by
    have hc : (x/2).Coprime q :=
      (h.coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h.even))).of_dvd_right
        (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hc' := ((Nat.coprime_two_right.mpr half).mul_right hc).of_dvd_left hg
    simp [minDigit, powerCoeff, hc'.gcd_eq_one]
  have hr' : radical x ≤ 20 * content x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.radical_pos x)
    linarith only [hr,le_radical_mul_content h.one_lt]
  have hd : q < 5 * content x := by
    nlinarith only [hx,le_radical_mul_content h.one_lt,Nat.mul_le_mul_right (content x) hr',
      Nat.zero_le q,Nat.zero_le (content x)]
  have hp : 2 * pivot x = x := by
    rw [pivot,hv,one_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h.even)]
  refine ⟨h.exact ha hb t ?_ ?_,he⟩
  · intro p hm
    rw [hv,he,one_mul]
    exact odd_weight h hx.symm hg half (by omega) hr' hm
  rw [he]
  exact square_pivot h hx.symm hr hq₀ hv hp hd

/-- For a prime q ≥ 5, a square-root bound on the radical of q²+1
makes the divisibility obstruction exact. -/
theorem energy_square_radical (hq : q.Prime) (hq₀ : 5 ≤ q)
    (hr : radical (q^2+1) ^ 2 ≤ 20 * (q^2+1)) :
    energy 1 (q^2) = ↑(content (q^2+1)) := by
  have ho : 2 < q := by omega
  set x := q^2+1 with hx
  have h : Neighbours x q 2 := ⟨hq, ho, le_rfl, Or.inr hx.symm⟩
  have t := h.layout_of_unit (a := 1) (b := q^2) (by omega) (Or.inl rfl)
  obtain ⟨he,hd⟩ := h.exact_of_square_plus Nat.one_pos (pow_pos hq.pos _) t hx hq₀ hr
  rw [he,hd]

/-- The former bound also applies to odd primes without a separate cutoff. -/
theorem energy_square_plus_one (hq : q.Prime) (ho : 2 < q) (hr : radical (q^2+1) ≤ 2*q) :
    energy 1 (q^2) = ↑(content (q^2+1)) := by
  have h5 : 5 ≤ q := by
    by_contra! h
    rw [Nat.radical_eq_prod_primeFactors] at hr
    interval_cases q
    · exact absurd hr (by decide +kernel)
    exact absurd hq (by decide)
  apply energy_square_radical hq h5
  nlinarith [Nat.pow_le_pow_left hr 2]

end ArithmeticDerivative.Pasten
