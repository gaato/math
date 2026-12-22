module

public import ArithmeticDerivative.Pasten.Imbalance
public import ArithmeticDerivative.Pasten.ThinExponent
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attainment for powers of exponent at least three

The size of the forced digit pays for all the odd digits and for
the adjustment at two. We use only integral estimates throughout.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset UniqueFactorizationMonoid

variable {x q j a b : ℕ}

private theorem large_base (h : Neighbours x q j) (hj : 3 ≤ j) (hr : radical x < q) :
    2*j + 4 ≤ q ∧ (j = 3 → 17 ≤ q) := by
  have hp := h.1
  have hq := h.2.1
  have hx := h.2.2.2
  by_cases he : j = 3
  · subst j
    suffices 17 ≤ q by omega
    by_contra! hsmall
    rw [Nat.radical_eq_prod_primeFactors] at hr
    have hx' : x = q^3-1 ∨ x = q^3+1 := by omega
    rcases hx' with rfl|rfl <;> interval_cases q <;>
      first | exact absurd hp (by decide) | exact absurd hr (by decide +kernel)
  have hb := h.thin_exponent (by omega) hr
  by_cases hm : q = 11 ∧ j = 4
  · obtain ⟨rfl,rfl⟩ := hm
    rw [Nat.radical_eq_prod_primeFactors] at hr
    have hx' : x = 11^4-1 ∨ x = 11^4+1 := by omega
    rcases hx' with rfl|rfl <;> exact absurd hr (by decide +kernel)
  omega

private theorem bit_cost {k : ℕ} (hk : 4 ≤ k) : 3*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

private theorem square_cost (hq : 11 ≤ q) (hj : 4 ≤ j) :
    j^2 ≤ 3*q^(j-3) := by
  induction j, hj using Nat.le_induction with
  | base => simp only [show 4-3 = 1 by decide,pow_one]; omega
  | succ i hi ih =>
    rw [show i+1-3 = (i-3)+1 by omega,pow_succ q,← mul_assoc]
    exact le_trans (show (i+1)^2 ≤ i^2*11 by nlinarith) (Nat.mul_le_mul ih hq)

private theorem logarithmic_cost (h : Neighbours x q j) (hj : 3 ≤ j) (hr : radical x < q) :
    j^2*(Nat.log 2 q + 1) ≤ 3*q^(j-2) := by
  obtain ⟨hq,h₃⟩ := large_base h hj hr
  have hp := Nat.pow_log_le_self 2 h.1.ne_zero
  by_cases ht : j = 3
  · subst j
    have := bit_cost (Nat.le_log_of_pow_le (by decide : 1 < 2)
      (show 2^4 ≤ q by have := h₃ rfl; omega))
    rw [show 3-2 = 1 by decide,pow_one]
    omega
  have hl : Nat.log 2 q + 1 ≤ q :=
    (Nat.lt_pow_self (n := Nat.log 2 q) (by decide : 1 < 2)).trans_le hp
  rw [show j-2 = (j-3)+1 by omega,pow_succ q,← mul_assoc]
  exact Nat.mul_le_mul (square_cost (by omega) (by omega)) hl

private theorem digit_lower (h : Neighbours x q j) (hr : radical x < q) :
    q^(j-1) ≤ j * minDigit x (powerCoeff q j) := by
  have h₀ := Nat.radical_pos x
  have hj := h.2.2.1
  have hq : q^(j-1) * q = q^j := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hx := h.2.2.2
  have he := Nat.mul_le_mul_right (q^(j-1)) (show radical x + 1 ≤ q from hr)
  have hp := pow_pos h.1.pos (j-1)
  apply Nat.le_of_mul_le_mul_left _ h₀
  linarith only [h.minDigit_bound,hq,hp,he,show q^j ≤ x+1 by omega]

private theorem order_bound (h : Neighbours x q j) (hj : 3 ≤ j) (hr : radical x < q) :
    q * (x.factorization 2 + oddOrder x) ≤ 3 * minDigit x (powerCoeff q j) := by
  let w := Nat.log 2 q + 1
  have hx : x ≤ 2^(w*j) := by
    have := h.2.2.2
    rw [pow_mul]
    have hp := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q)
      (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one] at hp
    unfold w
    omega
  have ho := h.order_le hx
  rw [Nat.log_pow (by decide)] at ho
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j by omega)
  calc
    _ ≤ j * (q * (w*j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ho)
    _ = j^2 * w * q := by ring
    _ ≤ 3 * q^(j-2) * q := Nat.mul_le_mul_right _ (logarithmic_cost h hj hr)
    _ = 3 * q^(j-1) := by rw [mul_assoc,← pow_succ,show j-2+1 = j-1 by omega]
    _ ≤ _ := by rw [mul_left_comm j]; exact Nat.mul_le_mul_left 3 (digit_lower h hr)

private theorem pivot_slack (h : Neighbours x q j) (hj : 3 ≤ j) (hr : radical x < q) :
    q * powerCoeff q j + 3 * pivot x ≤ q * pivot x := by
  obtain ⟨hbase,_⟩ := large_base h hj hr
  have hx := h.2.2.2
  have hq := Nat.le_pow (a := q) (show 0 < j by omega)
  have hu : j ≤ pivot x := by have := h.pivot_large; omega
  have hv : q^j ≤ 2*pivot x+1 := by have := h.pivot_large; omega
  rw [mul_comm q (powerCoeff q j),powerCoeff_mul q (by omega)]
  linarith only [Nat.mul_le_mul_right (pivot x) hbase, Nat.mul_le_mul_left j hv,hu]

/-- In the thin case at exponent ≥ 3, reductions directly against two
already suffice. This includes the lower neighbour. -/
theorem Neighbours.exact_of_higher (h : Neighbours x q j) (ha : 0 < a) (hb : 0 < b)
    (t : Layout a b x (q^j) 1) (hj : 3 ≤ j) (hr : radical x < q) :
    energy a b = ↑(minDigit x (powerCoeff q j)) := by
  have hl := order_bound h hj hr
  apply h.exact ha hb t
  · intro p hp
    obtain ⟨hp₂,hp⟩ := mem_erase.mp hp
    have hd : 2*p ∣ radical x := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact ((Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hp)).mpr
        hp₂.symm).mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem _ h.even) (dvd_prod_of_mem _ hp)
    have hle := (Nat.le_of_dvd (Nat.radical_pos x) hd).trans hr.le
    have h' := Nat.mul_le_mul (show x.factorization 2 ≤ x.factorization 2+oddOrder x by omega) hle
    rw [mul_comm q] at hl
    linarith [show x.factorization 2 * p / 2 * 2 ≤ x.factorization 2 * p from
      Nat.div_mul_le_self .., Nat.zero_le (oddOrder x)]
  apply Nat.le_of_mul_le_mul_left _ h.1.pos
  have ho := (Nat.mul_le_mul_left q (Nat.le_add_left (oddOrder x) (x.factorization 2))).trans hl
  linarith only [Nat.mul_le_mul_right (minDigit x (powerCoeff q j)) (pivot_slack h hj hr),
    Nat.mul_le_mul_left (pivot x) ho]

end ArithmeticDerivative.Pasten
