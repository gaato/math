module

public import ArithmeticDerivative.Partial.Rational.Affine
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Rational right-hand sides violating the degree bound

Use the numerator (X+1)⋯(X+n) and the linear denominator X+b.
Choosing b = F(p)-p adds the solution p to all n negative roots.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Polynomial

def rising : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => rising n * (X + C (n+1))

private theorem rising_pos (n i : ℕ) (hi : i ≤ n) : 0 < (rising n).coeff i := by
  induction n generalizing i with
  | zero => simp [rising, show i = 0 by omega]
  | succ n ih =>
    rw [rising, mul_add, coeff_add, coeff_mul_C]
    cases i with
    | zero => exact Nat.add_pos_right _ (Nat.mul_pos (ih 0 (Nat.zero_le n)) (by omega))
    | succ i =>
      rw [coeff_mul_X]
      exact Nat.add_pos_left (ih i (by omega)) _

theorem rising_degree (n : ℕ) : (rising n).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (rising_pos n n le_rfl).ne')
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising]
    exact natDegree_mul_le.trans (by rw [natDegree_X_add_C]; omega)

private theorem rising_roots (n : ℕ) (x : ℚ) :
    (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ x = -↑i := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising, eval₂_mul, mul_eq_zero, ih, eval₂_add, eval₂_X, eval₂_C, add_eq_zero_iff_eq_neg]
    constructor
    · rintro (⟨i,hi,hl,rfl⟩ | h)
      · exact ⟨i, hi, by omega, rfl⟩
      · exact ⟨n+1, by omega, le_rfl, h⟩
    · rintro ⟨i,hi,hl,rfl⟩
      rcases Nat.eq_or_lt_of_le hl with rfl | h
      · exact Or.inr rfl
      · exact Or.inl ⟨i, hi, by omega, rfl⟩

private theorem rising_unit {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p) :
    ¬p ∣ (rising n).eval p := by
  induction n with
  | zero => simpa [rising] using hp.not_dvd_one
  | succ n ih =>
    rw [rising, eval_mul, eval_add, eval_X, eval_C, hp.dvd_mul, ← Nat.dvd_add_iff_right (dvd_refl p)]
    exact not_or.mpr ⟨ih (by omega), Nat.not_dvd_of_pos_of_lt (by omega) hn⟩

private theorem rising_large {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p + (n+2) < (rising (n+2)).eval p := by
  have h (i : ℕ) : 1 < (rising (i+1)).eval p := by
    induction i with
    | zero => simp [rising, hp.pos]
    | succ i ih =>
      rw [rising, eval_mul, eval_add, eval_X, eval_C]
      exact ih.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  rw [rising, eval_mul, eval_add, eval_X, eval_C]
  simpa using Nat.mul_lt_mul_of_pos_right (h n) (show 0 < p+(n+2) by omega)

/-- In every degree n ≥ 2 one can choose a prime and a linear denominator
with no common root with the numerator. Every coefficient is a p-adic unit.
The n distinct negative inputs and the positive input p all solve the equation. -/
theorem rationalFamily (n : ℕ) (hn : 2 ≤ n) :
    ∃ p b : ℕ, p.Prime ∧ n < p ∧ n < b ∧ ¬p ∣ b ∧
      (rising n).natDegree = n ∧
      (∀ i ≤ n, ¬p ∣ (rising n).coeff i) ∧
      (∀ x : ℚ, (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 → x + b ≠ 0) ∧
      ∀ x : ℚ, (x = p ∨ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ x = -↑i) →
        x + b ≠ 0 ∧ dp p x = (rising n).eval₂ (Nat.castRingHom ℚ) x / (x + b) := by
  let m := (Finset.range (n+1)).sup (rising n).coeff
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (max n m + 1)
  have hnp : n < p := by omega
  have hlarge : p + n < (rising n).eval p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k]
    exact rising_large hp k
  let b := (rising n).eval p - p
  have hb : n < b := by unfold b; omega
  have he : p + b = (rising n).eval p := by unfold b; omega
  have hv (i : ℕ) (hi : i ≤ n) : -(i : ℚ) + b ≠ 0 := by
    have h : (i : ℚ) < b := by exact_mod_cast hi.trans_lt hb
    exact ne_of_gt (by rw [add_comm, ← sub_eq_add_neg]; exact sub_pos.mpr h)
  refine ⟨p,b,hp,hnp,hb,?_,rising_degree n,?_,?_,?_⟩
  · rw [Nat.dvd_add_iff_right (dvd_refl p), he]
    exact rising_unit hp n hnp
  · intro i hi
    have hl : (rising n).coeff i ≤ m :=
      Finset.le_sup (f := (rising n).coeff) (Finset.mem_range.mpr (by omega))
    exact Nat.not_dvd_of_pos_of_lt (rising_pos n i hi) (by omega)
  · intro x hx
    obtain ⟨i,_,h₂,rfl⟩ := (rising_roots n x).mp hx
    exact hv i h₂
  intro x hx
  rcases hx with rfl | ⟨i,h₁,h₂,rfl⟩
  · have h : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpb : (p : ℚ) + b ≠ 0 := by positivity
    refine ⟨hpb,?_⟩
    have e : (rising n).eval₂ (Nat.castRingHom ℚ) (↑p) = (p : ℚ) + b := by
      simp [← he]
    rw [e, div_self hpb, dp_eq hp, padicValRat.self hp.one_lt, Int.cast_one,
      mul_one, div_self h]
  · refine ⟨hv i h₂,?_⟩
    have h : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt h₁ (h₂.trans_lt hnp)
    rw [(rising_roots n _).mpr ⟨i,h₁,h₂,rfl⟩, dp_eq hp, padicValRat.neg,
      padicValRat.of_nat, ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd h]
    simp

end ArithmeticDerivative.PartialQ
