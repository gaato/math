module

public import ArithmeticDerivative.Partial.Rational.Quotient
public import ArithmeticDerivative.Partial.Rational.RationalFunction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum

/-!
# Attainment of both quotient bounds

The rising-factorial examples exhaust their fibers in degrees at least
four. A quadratic with constant denominator has four solutions at 3.
Linear numerators and constant denominators admit arbitrarily many solutions.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Polynomial

variable {p n b : ℕ} {P Q : ℚ[X]} {a c : ℚ}

theorem UnitEnds.of_const (hc : padicNorm p c = 1) : UnitEnds p (C c) where
  integral i := by rw [coeff_C]; split <;> simp [hc]
  constant := by simpa using hc
  leading := by simpa using hc

theorem UnitEnds.linear (ha : padicNorm p a = 1) (hc : padicNorm p c = 1) :
    UnitEnds p (C a * X + C c) ∧ (C a * X + C c).natDegree = 1 := by
  have hn : a ≠ 0 := fun he => by simp [he] at ha
  have hd : (C a * X + C c).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X _ hn]
    rw [natDegree_C,natDegree_C_mul_X _ hn]
    decide
  refine ⟨⟨?_,?_,?_⟩,hd⟩
  · rintro (_|_|i)
    · simp [hc]
    · simp [ha]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · simp [hc]
  · rw [← coeff_natDegree,hd]
    simp [ha]

theorem UnitEnds.of_monic_linear (hc : padicNorm p c = 1) : UnitEnds p (X + C c) := by
  simpa only [map_one,one_mul] using (UnitEnds.linear padicNorm.one hc).1

theorem UnitEnds.mul [Fact p.Prime] (hP : UnitEnds p P) (hQ : UnitEnds p Q) :
    UnitEnds p (P*Q) := by
  constructor
  · intro i
    rw [coeff_mul]
    refine padicNorm.sum_le' (fun ij _ => ?_) zero_le_one
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (hQ.integral _)).trans (hP.integral _)
  · rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,padicNorm.mul,hP.constant,hQ.constant,one_mul]
  · rw [leadingCoeff_mul,padicNorm.mul,hP.leading,hQ.leading,one_mul]

private theorem rising_upper (hp : p.Prime) (hn : 4 ≤ n) (hb : ¬p ∣ b)
    (hu : ∀ i ≤ n, ¬p ∣ (rising n).coeff i) :
    let S := {x : ℚ | x + b ≠ 0 ∧ dp p x = (rising n).eval₂ (Nat.castRingHom ℚ) x / (x+b)}
    S.Finite ∧ S.ncard ≤ n+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := (rising n).map (Nat.castRingHom ℚ)
  have hd : F.natDegree = n := by
    unfold F
    rw [natDegree_map_eq_of_injective
      (show Function.Injective (Nat.castRingHom ℚ) from Nat.cast_injective),rising_degree]
  have hc (i : ℕ) : F.coeff i = ((rising n).coeff i : ℚ) := coeff_map _ _
  have hf : UnitEnds p F := by
    constructor
    · intro i
      rw [hc]
      exact padicNorm.of_nat _
    · rw [hc]
      exact (padicNorm.nat_eq_one_iff _).mpr (hu 0 (Nat.zero_le _))
    · rw [← coeff_natDegree,hd,hc]
      exact (padicNorm.nat_eq_one_iff _).mpr (hu n le_rfl)
  have hg := UnitEnds.of_monic_linear ((padicNorm.nat_eq_one_iff b).mpr hb)
  have h := quotient_bound hp hf hg (by rw [hd,natDegree_X_add_C]; omega)
  rw [hd,natDegree_X_add_C,ite_eq_right (by omega : n ≠ 1 + 2)] at h
  simpa only [quotientFiber,F,eval_map,eval_add,eval_X,eval_C] using h

/-- In degrees n ≥ 4 the n negative inputs and p from the counterexample
family are all the solutions. The numerator and denominator have no common root. -/
theorem rationalFamily_exact (n : ℕ) (hn : 4 ≤ n) :
    ∃ p b : ℕ, p.Prime ∧ n < p ∧ n < b ∧ ¬p ∣ b ∧
      (∀ i ≤ n, ¬p ∣ (rising n).coeff i) ∧
      (∀ x : ℚ, (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 → x + b ≠ 0) ∧
      let S := {x : ℚ | x + b ≠ 0 ∧ dp p x = (rising n).eval₂ (Nat.castRingHom ℚ) x / (x+b)}
      S = insert (p : ℚ) ((fun i : ℕ => -(i : ℚ)) '' Set.Icc 1 n) ∧ S.ncard = n+1 := by
  obtain ⟨p,b,hp,hpn,hbn,hb,_,hu,hcop,hw⟩ := rationalFamily n (by omega)
  refine ⟨p,b,hp,hpn,hbn,hb,hu,hcop,?_⟩
  let T := (fun i : ℕ => -(i : ℚ)) '' Set.Icc 1 n
  have hi : (p:ℚ) ∉ T := by
    rintro ⟨i,_,h⟩
    have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
    exact (neg_nonpos.mpr (Nat.cast_nonneg i)).not_gt (h ▸ hpos)
  have hc : (insert (p : ℚ) T).ncard = n+1 := by
    rw [Set.ncard_insert_of_notMem hi ((Set.finite_Icc ..).image _)]
    have hinj : Function.Injective (fun i : ℕ => -(i : ℚ)) :=
      neg_injective.comp Nat.cast_injective
    unfold T
    rw [Set.ncard_image_of_injective _ hinj,
      ← Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc]
    omega
  obtain ⟨hf,hc'⟩ := rising_upper hp hn hb hu
  have h := Set.eq_of_subset_of_ncard_le (s := insert (p : ℚ) T) (by
    rintro x (rfl|⟨i,⟨hl,hr⟩,rfl⟩)
    · exact hw _ (Or.inl rfl)
    · exact hw _ (Or.inr ⟨i,hl,hr,rfl⟩)) (hc'.trans_eq hc.symm) hf
  exact ⟨h.symm,by rw [← h]; exact hc⟩

/-- The negative-valuation solution 2/3 makes the extra term necessary. -/
theorem quotient_four :
    {x : ℚ | dp 3 x = -((x-1)*(x-10))/14} = {1,10,3,2/3} := by
  have h₁ : padicNorm 3 (-1) = 1 := by simp
  have h₁₀ : padicNorm 3 (-10) = 1 := by
    rw [padicNorm.neg]
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 3) 10).mpr (by decide)
  have h₁₄ : padicNorm 3 (-14) = 1 := by
    rw [padicNorm.neg]
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 3) 14).mpr (by decide)
  have hf := UnitEnds.mul (UnitEnds.of_monic_linear h₁) (UnitEnds.of_monic_linear h₁₀)
  have hd : ((X + C (-1)) * (X + C (-10)) : ℚ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _),
      natDegree_X_add_C,natDegree_X_add_C]
  have hb := quotient_bound Nat.prime_three hf (UnitEnds.of_const h₁₄)
    (by rw [hd,natDegree_C]; decide)
  have he : {x : ℚ | dp 3 x = -((x-1)*(x-10))/14}.Finite ∧
      {x : ℚ | dp 3 x = -((x-1)*(x-10))/14}.ncard ≤ 4 := by
    rw [hd,natDegree_C] at hb
    norm_num [quotientFiber,sub_eq_add_neg,div_neg,neg_div] at hb ⊢
    exact hb
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (he.2.trans ?_) he.1
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel
  · norm_num [Set.ncard_insert_of_notMem,Set.mem_insert_iff]

/-- The affine record examples with their actual leading coefficients. -/
theorem quotient_affine (hp : p.Prime) (k : ℕ) :
    let P : ℚ[X] := C (-(affineRecord p k : ℚ)) * X + C 1
    UnitEnds p P ∧ UnitEnds p (1 : ℚ[X]) ∧ P.natDegree = 1 ∧
      P.leadingCoeff = -(affineRecord p k : ℚ) ∧ (quotientFiber p P 1).ncard = k+2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : padicNorm p (-(affineRecord p k : ℚ)) = 1 := by
    rw [padicNorm.neg]
    exact (padicNorm.nat_eq_one_iff _).mpr (affineRecord_unit hp k)
  obtain ⟨hf,hd⟩ := UnitEnds.linear hu padicNorm.one
  have hg : UnitEnds p (1 : ℚ[X]) := by simpa using UnitEnds.of_const (p := p) padicNorm.one
  have h : (quotientFiber p (C (-(affineRecord p k : ℚ)) * X + C 1) 1).ncard = k+2 := by
    simpa [quotientFiber,sub_eq_add_neg,add_comm (1 : ℚ)] using affine_exact hp k
  refine ⟨hf,hg,hd,?_,h⟩
  rw [← coeff_natDegree,hd]
  simp [coeff_one]

/-- At degree difference one even the same coefficient restrictions allow
every multiplicity k + 2 at every prime. -/
theorem quotient_unbounded (hp : p.Prime) (k : ℕ) :
    ∃ P : ℚ[X], UnitEnds p P ∧ UnitEnds p (1 : ℚ[X]) ∧ P.natDegree = 1 ∧
      (quotientFiber p P 1).Finite ∧ (quotientFiber p P 1).ncard = k+2 := by
  obtain ⟨hf,hg,hd,_,h⟩ := quotient_affine hp k
  exact ⟨_,hf,hg,hd,Set.finite_of_ncard_pos (by rw [h]; omega),h⟩

end ArithmeticDerivative.PartialQ
