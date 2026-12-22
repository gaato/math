module

public import ArithmeticDerivative.Partial.Rational.Quotient
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear coefficients of two split polynomials at 2

At the first height cut, attaining the bound in even degree would
force both polynomials to have even linear coefficient, even though
their difference has unit linear coefficient.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Finset Polynomial

theorem dyadic_unit_parts {z : ℚ} (h : padicNorm 2 z = 1) :
    ¬(2:ℤ) ∣ z.num ∧ ¬2 ∣ z.den := by
  have hd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  have he : padicNorm 2 z.num = padicNorm 2 z.den := by
    have hh := (div_eq_iff hd).mp z.num_div_den
    rw [hh,padicNorm.mul,h,one_mul]
  have hu : ¬2 ∣ z.den := by
    intro hb
    have ha := (padicNorm.int_lt_one_iff z.num (p := 2)).mp
      (he.trans_lt ((padicNorm.nat_lt_one_iff _).mpr hb))
    have hn : 2 ∣ z.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ha
    exact Nat.prime_two.not_dvd_one (z.reduced.gcd_eq_one ▸ Nat.dvd_gcd hn hb)
  have hv := (padicNorm.nat_eq_one_iff (p := 2) _).mpr hu
  have hn := (padicNorm.int_eq_one_iff (p := 2) _).mp (he.trans hv)
  exact ⟨hn,hu⟩

private theorem dyadic_unit {z : ℚ} (h : padicNorm 2 z = 1) :
    padicNorm 2 (z - 1) < 1 := by
  have hd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  obtain ⟨hn,hu⟩ := dyadic_unit_parts h
  have hv := (padicNorm.nat_eq_one_iff (p := 2) _).mpr hu
  rw [← z.num_div_den,div_sub_one hd,padicNorm.div,hv,div_one,
    ← Int.cast_natCast,← Int.cast_sub]
  apply (padicNorm.int_lt_one_iff _).mpr
  norm_num at hn ⊢
  omega

private theorem split_linear {P : ℚ[X]} {s : Finset ℚ}
    (hP : P ≠ 0) (hd : P.natDegree = s.card)
    (hr : ∀ x ∈ s, P.eval x = 0) (hn : ∀ x ∈ s, x ≠ 0) :
    P.coeff 1 = -(P.coeff 0 * ∑ x ∈ s, x⁻¹) := by
  have eq := roots_eq_of_natDegree_le_card_of_ne_zero hr hd.le hP
  have prod := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := P) (by rw [eq,hd]; rfl)
  rw [eq] at prod
  change C P.leadingCoeff * (∏ x ∈ s, (X - C x)) = P at prod
  have aux (t : Finset ℚ) (ht : ∀ x ∈ t, x ≠ 0) :
      (∏ x ∈ t, (X - C x)).coeff 1 = -((∏ x ∈ t, (X - C x)).coeff 0 * ∑ x ∈ t, x⁻¹) := by
    induction t using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert x t hx ih =>
      have hx0 := ht x (mem_insert_self ..)
      rw [prod_insert hx,mul_coeff_one,sum_insert hx,
        ih (fun y hy => ht y (mem_insert_of_mem hy))]
      simp only [coeff_sub,coeff_C,coeff_X,ite_true,ite_false,one_ne_zero,
        coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_X,eval_C]
      field_simp
      ring
  conv_lhs => rw [← prod,coeff_C_mul,aux s hn]
  conv_rhs => rw [← prod,coeff_C_mul]
  ring

/-- A full set of distinct dyadic unit roots in even degree, or of
negative-valuation roots in any positive degree, forces a small linear term. -/
theorem small_linear_of_split {P : ℚ[X]} {s : Finset ℚ} (hP : padicNorm 2 (P.coeff 0) = 1)
    (hs : s.Nonempty) (hd : P.natDegree = s.card) (hr : ∀ x ∈ s, P.eval x = 0)
    (hv : (Even s.card ∧ ∀ x ∈ s, padicValRat 2 x = 0) ∨
      (∀ x ∈ s, padicValRat 2 x < 0)) : padicNorm 2 (P.coeff 1) < 1 := by
  have hn (x : ℚ) (hx : x ∈ s) : x ≠ 0 := by
    rintro rfl
    rw [coeff_zero_eq_eval_zero,hr 0 hx] at hP
    simp at hP
  rw [split_linear (by rintro rfl; simp at hP) hd hr hn,padicNorm.neg,padicNorm.mul,hP,one_mul]
  rcases hv with ⟨he,hv⟩|hv
  · have hu (x : ℚ) (hx : x ∈ s) : padicNorm 2 (x⁻¹ - 1) < 1 := by
      apply dyadic_unit
      rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero (hn x hx)),padicValRat.inv,hv x hx]
      simp
    have h := padicNorm.sum_lt hs hu
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h
    have hc := (padicNorm.nat_lt_one_iff (p := 2) _).mpr (even_iff_two_dvd.mp he)
    exact sub_add_cancel (∑ x ∈ s, x⁻¹) (s.card : ℚ) ▸
      (padicNorm.nonarchimedean.trans_lt (max_lt h hc))
  apply padicNorm.sum_lt hs
  intro x hx
  rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero (hn x hx)),padicValRat.inv,neg_neg]
  exact zpow_lt_one_of_neg₀ (by norm_num) (hv x hx)

end ArithmeticDerivative.PartialQ
