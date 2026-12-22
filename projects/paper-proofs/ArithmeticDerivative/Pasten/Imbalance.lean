module

public import ArithmeticDerivative.Pasten.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quantitative range where the forced digit is optimal
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

variable {a b x q j c : ℕ}

theorem Neighbours.order_le (h : Neighbours x q j) (hx : x ≤ c) :
    x.factorization 2 + oddOrder x ≤ Nat.log 2 c := by
  rw [oddOrder,add_sum_erase _ _ h.even]
  apply Nat.le_log_of_pow_le (by decide)
  rw [← prod_pow_eq_pow_sum]
  apply le_trans _ hx
  apply le_trans _ (Nat.prod_primeFactors_pow_factorization (by linarith [h.one_lt] : x ≠ 0)).ge
  exact prod_le_prod fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

theorem Neighbours.pivot_large (h : Neighbours x q j) : x ≤ 2 * pivot x := by
  have h₂ := Nat.dvd_of_mem_primeFactors h.even
  have hv := Nat.prime_two.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h.even).2.2 h₂
  rw [pivot,mul_left_comm,Nat.mul_div_cancel' h₂]
  exact Nat.le_mul_of_pos_left _ hv

private theorem power_le (h : Neighbours x q j) (hq : 8*j ≤ q) :
    2*powerCoeff q j ≤ pivot x := by
  have hx := h.one_lt
  have hj : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) h.2.2.1
  have hh : q^j ≤ 2*x := by have := h.2.2.2; omega
  apply Nat.le_of_mul_le_mul_right _ h.1.pos
  rw [mul_assoc,powerCoeff_mul _ hj]
  linarith only [Nat.mul_le_mul_left j hh,Nat.mul_le_mul_left j h.pivot_large,
    Nat.mul_le_mul_left (pivot x) hq]

theorem Neighbours.imbalance (h : Neighbours x q j)
    (hy : q^j ≤ c) (hbig : 8 * Nat.log 2 c * radical x ≤ q) :
    4*q ≤ minDigit x (powerCoeff q j) := by
  have hj : j ≤ Nat.log 2 c :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left h.1.two_le _).trans hy)
  have h₁ : 8*j*radical x ≤ q :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hj)).trans hbig
  have h₂ : q*q ≤ q^j := by
    rw [← sq]
    exact Nat.pow_le_pow_right h.1.pos h.2.2.1
  have h₃ : q^j ≤ 2*x := by have := h.2.2.2; have := h.one_lt; omega
  apply Nat.le_of_mul_le_mul_right _ h.1.pos
  linarith only [Nat.mul_le_mul_right (minDigit x (powerCoeff q j)) h₁,h₂,h₃,h.minDigit_bound]

/-- In the range that could obstruct uniform half loss, even the
largest admissible odd residue is much smaller than the forced digit. -/
theorem Neighbours.exact_of_imbalance (h : Neighbours x q j) (ha : 0 < a) (hb : 0 < b)
    (t : Layout a b x (q^j) 1) (hbig : 8 * Nat.log 2 (a+b) * radical x ≤ q) :
    energy a b = ↑(minDigit x (powerCoeff q j)) := by
  let d := minDigit x (powerCoeff q j)
  obtain ⟨hx,hy,_⟩ := t.le
  have hl := h.order_le hx
  have hj : j ≤ Nat.log 2 (a+b) :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left h.1.two_le _).trans hy)
  have he : 8*Nat.log 2 (a+b) ≤ q :=
    (Nat.le_mul_of_pos_right _ (Nat.radical_pos x)).trans hbig
  have hd := h.imbalance hy hbig
  apply h.exact ha hb t
  · intro p hp
    have hpr : p ∣ radical x := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact dvd_prod_of_mem _ (mem_erase.mp hp).2
    have h' := Nat.mul_le_mul (show x.factorization 2 ≤ 8*Nat.log 2 (a+b) by omega)
      (Nat.le_of_dvd (Nat.radical_pos x) hpr)
    omega
  have hp := power_le h (by omega)
  have ho : 2*oddOrder x ≤ d := by unfold d; omega
  linarith only [Nat.mul_le_mul_right d hp,Nat.mul_le_mul_left (pivot x) ho]

end ArithmeticDerivative.Pasten
