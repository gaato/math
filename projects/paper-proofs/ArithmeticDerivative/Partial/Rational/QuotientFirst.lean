module

public import ArithmeticDerivative.Partial.Rational.QuotientHeight
public import ArithmeticDerivative.Partial.Rational.QuotientPairs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exact maximum for the first positive height record

Realize prescribed unit roots of P and negative roots of R = P + XQ.
The value constraint at p ensures both the extra solution and a unit
constant coefficient for Q. A separate quadratic supplies the four
solutions at 2 without cancelling the leading terms.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ
open Finset Polynomial NumberTheory.RationalHeight FirstHeight

variable {p n B : ℕ} {P Q R : ℚ[X]} {s t : Finset ℚ} {x : ℚ}

/-- The upper bound up to height 1 + p^p, with no coprimality hypothesis. -/
theorem quotient_first_bound (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hn : 2 ≤ P.natDegree)
    (hB : B ≤ 1 + p^p) (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ B) :
    (quotientFiber p P Q).ncard ≤ 2 * P.natDegree - firstHeightLoss p P.natDegree B := by
  have h : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p 1 := by
    simpa [affineRecord] using hh.trans hB
  unfold firstHeightLoss
  split
  · next he =>
      obtain ⟨rfl,he,hl⟩ := he
      have := quotient_first_dyadic hP hQ hd hn he (hl.imp_right (hh.trans_lt ·)) h
      omega
  · exact quotient_height_nonlin hp hP hQ hd hn one_pos h

namespace FirstHeight

private theorem constant (s : Finset ℚ) : (splitAt s).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero,splitAt,eval_prod]

private theorem degree (hs : ∀ a ∈ s, a ≠ 0) : (splitAt s).natDegree = s.card := by
  have hd (a : ℚ) (ha : a ∈ s) : (1 - C a⁻¹ * X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X _ (inv_ne_zero (hs _ ha))]
    rw [natDegree_one,natDegree_C_mul_X _ (inv_ne_zero (hs _ ha))]
    decide
  rw [splitAt,natDegree_prod _ _ (fun a ha he => by simpa [he] using hd a ha),
    sum_congr rfl hd,sum_const,smul_eq_mul,mul_one]

private theorem root (hx : x ∈ s) (hn : x ≠ 0) : (splitAt s).eval x = 0 := by
  rw [splitAt,eval_prod]
  exact prod_eq_zero hx (by simp [hn])

private theorem nonroot (hn : ∀ a ∈ s, a ≠ 0) (hx : x ∉ s) : (splitAt s).eval x ≠ 0 := by
  rw [splitAt,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro a ha
  simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C]
  intro h
  apply hx
  have hz := hn a ha
  have he : a = x := by
    field_simp at h
    exact sub_eq_zero.mp (by simpa using h)
  exact he ▸ ha

private theorem coprime (hn : ∀ a ∈ s, a ≠ 0) (hnz : ∀ a ∈ s, Q.eval a ≠ 0) :
    IsCoprime (splitAt s) Q := by
  apply IsCoprime.prod_left
  intro a ha
  have he : 1 - C a⁻¹ * X = C (-a⁻¹) * (X-C a) := by
    rw [mul_sub,← map_mul,neg_mul,inv_mul_cancel₀ (hn a ha),map_neg,map_neg,map_one]
    ring
  rw [he,isCoprime_mul_unit_left_left (isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (hn a ha))))),
    (irreducible_X_sub_C a).coprime_iff_not_dvd,dvd_iff_isRoot]
  exact hnz a ha

variable [hp : Fact p.Prime]

private theorem units (hs : ∀ a ∈ s, level p 0 a) : UnitEnds p (splitAt s) := by
  induction s using Finset.induction_on with
  | empty => simpa [splitAt] using UnitEnds.of_const (p := p) padicNorm.one
  | @insert a s ha ih =>
    obtain ⟨hn,_,hv⟩ := hs a (mem_insert_self ..)
    have h : padicNorm p (-a⁻¹) = 1 := by
      rw [padicNorm.neg,padicNorm.eq_zpow_of_ne_zero (inv_ne_zero hn),padicValRat.inv,hv]
      simp
    rw [split_insert ha,sub_eq_neg_add,← neg_mul,← map_neg,← map_one C]
    exact (UnitEnds.linear h padicNorm.one).1.mul (ih fun x hx => hs x (mem_insert_of_mem hx))

private theorem integral (hs : ∀ a ∈ s, a ≠ 0 ∧ padicValRat p a ≤ 0) :
    ∀ i, padicNorm p ((splitAt s).coeff i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [splitAt,prod_empty,coeff_one]
    split <;> simp
  | @insert a s ha ih =>
    obtain ⟨hn,hv⟩ := hs a (mem_insert_self ..)
    have h : padicNorm p a⁻¹ ≤ 1 := by
      rw [padicNorm.eq_zpow_of_ne_zero (inv_ne_zero hn),padicValRat.inv,neg_neg]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) hv
    have hl (j : ℕ) : padicNorm p ((1 - C a⁻¹ * X).coeff j) ≤ 1 := by
      rw [coeff_sub,coeff_C_mul_X,coeff_one]
      refine padicNorm.sub.trans (max_le ?_ ?_) <;> split <;> simp [h]
    intro i
    rw [split_insert ha,coeff_mul]
    refine padicNorm.sum_le' (fun ij _ => ?_) zero_le_one
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      (ih (fun x hx => hs x (mem_insert_of_mem hx)) ij.2)).trans (hl ij.1)

/-- Divide the difference by X. The constant coefficient of Q is a unit
because Q(p) = P(p) is a unit and Q has integral coefficients. -/
private theorem divide (hP : UnitEnds p P) (hP₀ : P.coeff 0 = 1)
    (hR : ∀ i, padicNorm p (R.coeff i) ≤ 1) (hR₀ : R.coeff 0 = 1)
    (hd : R.natDegree < P.natDegree)
    (he : ((p:ℚ)+1) * P.eval (p:ℚ) = R.eval (p:ℚ)) :
    ∃ Q : ℚ[X], UnitEnds p Q ∧ P.natDegree = Q.natDegree + 1 ∧
      P.leadingCoeff / Q.leadingCoeff = -1 ∧ P + X*Q = R ∧ Q.eval (p:ℚ) = P.eval (p:ℚ) := by
  let Q := (R-P).divX
  have heq : P + X*Q = R := by
    have h := X_mul_divX_add (R-P)
    rw [coeff_sub,hR₀,hP₀,sub_self,map_zero,add_zero] at h
    rw [show X * Q = R-P from h,add_sub_cancel]
  have hv : padicValRat p (p:ℚ) = 1 := padicValRat.self hp.out.one_lt
  have hn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have heval : Q.eval (p:ℚ) = P.eval (p:ℚ) := by
    rw [← heq,eval_add,eval_mul,eval_X] at he
    apply mul_left_cancel₀ hn
    linear_combination -he
  have hi (i : ℕ) : padicNorm p (Q.coeff i) ≤ 1 := by
    unfold Q
    rw [coeff_divX,coeff_sub]
    exact padicNorm.sub.trans (max_le (hR _) (hP.integral _))
  have hu : padicNorm p (Q.coeff 0) = 1 := by
    have ht := (padicNorm.nat_lt_one_iff (p := p) p).mpr (dvd_refl _)
    have hm := integral_nonexpansive hi (x := (0 : ℚ)) (by simp) ht.le
    rw [zero_sub,padicNorm.neg,heval] at hm
    have h := hP.unit_eval (show 0 < padicValRat p (p:ℚ) by omega)
    have hlt := hm.trans_lt ht
    rw [← h] at hlt
    have hu := padicNorm.add_eq_max_of_ne hlt.ne
    rwa [sub_add_cancel,max_eq_right hlt.le,h,← coeff_zero_eq_eval_zero] at hu
  have hdeg : P.natDegree = Q.natDegree + 1 := by
    unfold Q
    rw [natDegree_divX_eq_natDegree_tsub_one,natDegree_sub_eq_right_of_natDegree_lt hd]
    omega
  have hl : Q.leadingCoeff = -P.leadingCoeff := by
    have h := congrArg (fun F : ℚ[X] => F.coeff (Q.natDegree+1)) heq
    rw [coeff_add,coeff_X_mul,coeff_natDegree,← hdeg,coeff_natDegree,
      coeff_eq_zero_of_natDegree_lt hd] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨Q,⟨hi,hu,by rw [hl,padicNorm.neg,hP.leading]⟩,hdeg,?_,heq,heval⟩
  rw [hl,div_neg,div_self (val_unit hP.leading).1]

/-- Add the spare unit root to the second list exactly when the
dyadic obstruction applies. It does not enter the count. -/
private theorem auxiliary (hs : ∀ a ∈ s, level p 0 a) (ht : ∀ a ∈ t, level p p a)
    (hc : t.card + firstHeightLoss p n B + 1 = n)
    (he : ((p:ℚ)+1) * (splitAt s).eval (p:ℚ) =
      (splitAt t).eval (p:ℚ) * (1-(p:ℚ))^firstHeightLoss p n B) :
    ∃ R : ℚ[X], (∀ i, padicNorm p (R.coeff i) ≤ 1) ∧ R.coeff 0 = 1 ∧
      R.natDegree < n ∧ ((p:ℚ)+1) * (splitAt s).eval (p:ℚ) = R.eval (p:ℚ) ∧
      (∀ x ∈ s, R.eval x ≠ 0) ∧ (∀ x ∈ t, R.eval x = 0) := by
  have hu : ∃ u : Finset ℚ, t ⊆ u ∧ (∀ x ∈ u, x = 1 ∨ x ∈ t) ∧ u.card + 1 = n ∧
      (splitAt t).eval (p:ℚ) * (1-(p:ℚ))^firstHeightLoss p n B = (splitAt u).eval (p:ℚ) := by
    have h1 : (1:ℚ) ∉ t := fun h => (ht _ h).2.1 rfl
    unfold firstHeightLoss at hc ⊢
    split
    · next h =>
      rw [ite_eq_left h] at hc
      refine ⟨insert 1 t,subset_insert ..,fun x hx => mem_insert.mp hx,?_,?_⟩
      · rwa [card_insert_of_notMem h1]
      rw [split_insert h1]
      simp [mul_comm]
    · next h =>
      rw [ite_eq_right h] at hc
      exact ⟨t,Subset.rfl,fun _ hx => Or.inr hx,by omega,by simp⟩
  obtain ⟨u,hsub,hu,hcard,heval⟩ := hu
  have hv (a : ℚ) (ha : a ∈ u) : a ≠ 0 ∧ padicValRat p a ≤ 0 := by
    rcases hu a ha with rfl|h
    · simp
    exact ⟨(ht _ h).1,by rw [(ht _ h).2.2]; omega⟩
  have hz := fun a ha => (hv a ha).1
  refine ⟨splitAt u,integral hv,constant _,by rw [degree hz]; omega,he.trans heval,?_,
    fun x hx => root (hsub hx) (ht _ hx).1⟩
  intro x hx
  apply nonroot hz
  intro h
  rcases hu x h with h|h
  · exact (hs x hx).2.1 h
  have := (hs x hx).2.2
  have := (ht x h).2.2
  have := hp.out.pos
  omega

private theorem realize (hs : ∀ a ∈ s, level p 0 a) (ht : ∀ a ∈ t, level p p a)
    (hQ : UnitEnds p Q) (he : splitAt s + X*Q = R)
    (heval : Q.eval (p:ℚ) = (splitAt s).eval (p:ℚ))
    (hrs : ∀ x ∈ s, R.eval x ≠ 0) (hrt : ∀ x ∈ t, R.eval x = 0) :
    IsCoprime (splitAt s) Q ∧
      s.card + t.card + 1 ≤ (quotientFiber p (splitAt s) Q).ncard := by
  have hv := padicValRat.self hp.out.one_lt
  have hn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hSQ (x : ℚ) (hx : x ∈ s) : Q.eval x ≠ 0 := by
    intro hz
    apply hrs x hx
    rw [← he,eval_add,root hx (hs _ hx).1,eval_mul,hz,mul_zero,zero_add]
  refine ⟨coprime (fun a ha => (hs a ha).1) hSQ,?_⟩
  have hdis : Disjoint s t := by
    apply disjoint_left.mpr
    intro a ha hb
    exact hrs a ha (hrt a hb)
  have hp' : (p:ℚ) ∉ s ∪ t := by
    intro h
    rcases mem_union.mp h with h|h
    · have := (hs _ h).2.2; omega
    · have := (ht _ h).2.2; omega
  have hsub : ↑(insert (p:ℚ) (s ∪ t)) ⊆ quotientFiber p (splitAt s) Q := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · have hu := (val_unit (hQ.unit_eval (show 0 < padicValRat p (p:ℚ) by omega))).1
      refine ⟨hu,?_⟩
      rw [← heval,div_self hu,dp_eq hp.out,hv,Int.cast_one,mul_one,div_self hn]
    rcases mem_union.mp ha with hs'|ht'
    · refine ⟨hSQ a hs',?_⟩
      rw [root hs' (hs _ hs').1,zero_div,dp_eq hp.out,(hs _ hs').2.2]
      simp
    have h := hrt a ht'
    rw [← he,eval_add,eval_mul,eval_X] at h
    have hz : Q.eval a ≠ 0 := by
      intro hz
      rw [hz,mul_zero,add_zero] at h
      exact nonroot (fun x hx => (hs x hx).1) (fun hh => disjoint_left.mp hdis hh ht') h
    refine ⟨hz,?_⟩
    rw [dp_eq hp.out,(ht _ ht').2.2,Int.cast_neg,Int.cast_natCast,
      mul_neg,neg_div,mul_div_cancel_right₀ _ hn,eq_neg_of_add_eq_zero_left h,neg_div,
      mul_div_cancel_right₀ _ hz]
  have h := Set.ncard_le_ncard hsub (quotient_finite hp.out (units hs) hQ)
  rwa [Set.ncard_coe_finset,card_insert_of_notMem hp',card_union_of_disjoint hdis] at h

/-- Height three suffices in the exceptional quadratic. -/
private theorem dyadic_two :
    ∃ P Q : ℚ[X], P.natDegree = 2 ∧ Q.natDegree + 1 = 2 ∧ IsCoprime P Q ∧
      UnitEnds 2 P ∧ UnitEnds 2 Q ∧ height (P.leadingCoeff / Q.leadingCoeff) = 3 ∧
      (quotientFiber 2 P Q).Finite ∧ (quotientFiber 2 P Q).ncard = 4 := by
  let P : ℚ[X] := (X + C (-1)) * (C 3 * X + C 1)
  let Q : ℚ[X] := X + C 5
  have h₃ : padicNorm 2 3 = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by decide)
  have h₅ : padicNorm 2 5 = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) 5).mpr (by decide)
  obtain ⟨hu,hm⟩ := UnitEnds.linear h₃ padicNorm.one
  have hP : UnitEnds 2 P := (UnitEnds.of_monic_linear (by simp : padicNorm 2 (-1) = 1)).mul hu
  have hQ : UnitEnds 2 Q := UnitEnds.of_monic_linear h₅
  have hd : P.natDegree = 2 := by
    unfold P
    rw [natDegree_mul (X_add_C_ne_zero _) (leadingCoeff_ne_zero.mp (val_unit hu.leading).1),natDegree_X_add_C,hm]
  have hd' : Q.natDegree = 1 := natDegree_X_add_C _
  have hh : height (P.leadingCoeff / Q.leadingCoeff) = 3 := by
    unfold P Q
    rw [leadingCoeff_mul,leadingCoeff_X_add_C,leadingCoeff_X_add_C,
      ← coeff_natDegree,hm]
    simp only [one_mul,coeff_add,coeff_C_mul_X,coeff_C]
    decide +kernel
  have hf := quotient_finite Nat.prime_two hP hQ
  refine ⟨P,Q,hd,by rw [hd'],?_,hP,hQ,hh,hf,?_⟩
  · apply IsCoprime.symm
    unfold Q
    rw [← sub_neg_eq_add,← map_neg,(irreducible_X_sub_C (-5:ℚ)).coprime_iff_not_dvd,
      dvd_iff_isRoot]
    norm_num [Polynomial.IsRoot,P]
  have hle := quotient_height_nonlin Nat.prime_two hP hQ (by omega) hd.ge
    (by decide : 0 < 1) (by rw [hh]; decide)
  rw [hd] at hle
  have hsub : ({1,-1/3,2,1/4} : Set ℚ) ⊆ quotientFiber 2 P Q := by
    intro z hz
    simp only [quotientFiber,P,Q,eval_add,eval_mul,eval_X,eval_C]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> decide +kernel
  have h := Set.ncard_le_ncard hsub hf
  norm_num [Set.ncard_insert_of_notMem,Set.mem_insert_iff] at h
  exact le_antisymm hle h

end FirstHeight
/-- Attain the bound for every prime and every degree ≥ 2, even in reduced form. -/
theorem quotient_first_sharp (hp : p.Prime) (hn : 2 ≤ n)
    (hb : 1 ≤ B) (hB : B ≤ 1 + p^p) :
    ∃ P Q : ℚ[X], P.natDegree = n ∧ Q.natDegree + 1 = n ∧ IsCoprime P Q ∧
      UnitEnds p P ∧ UnitEnds p Q ∧ height (P.leadingCoeff / Q.leadingCoeff) ≤ B ∧
      (quotientFiber p P Q).Finite ∧ (quotientFiber p P Q).ncard = 2*n - firstHeightLoss p n B := by
  by_cases hex : p = 2 ∧ n = 2 ∧ 3 ≤ B
  · obtain ⟨rfl,rfl,h₃⟩ := hex
    obtain ⟨P,Q,hp,hq,hcop,hP,hQ,hh,hf,he⟩ := FirstHeight.dyadic_two
    refine ⟨P,Q,hp,hq,hcop,hP,hQ,hh.le.trans h₃,hf,?_⟩
    rw [he,firstHeightLoss,ite_eq_right (by omega)]
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,t,hs,hc,hu,ht,he⟩ := interpolate (p:=p) (B:=B) hn
    (fun h h' => lt_of_not_ge (fun hb => hex ⟨h,h',hb⟩))
  have hP := FirstHeight.units hu
  have hdeg := (FirstHeight.degree (fun a ha => (hu a ha).1)).trans hs
  obtain ⟨R,hi,h0,hd,hev,hrs,hrt⟩ := auxiliary hu ht hc he
  obtain ⟨Q,hQ,hd',hl,hPQ,heval⟩ := divide hP (FirstHeight.constant s) hi h0
    (hd.trans_eq hdeg.symm) hev
  obtain ⟨hcop,hlo⟩ := realize hu ht hQ hPQ heval hrs hrt
  have hh : height ((splitAt s).leadingCoeff / Q.leadingCoeff) ≤ B := by
    rw [hl,height_neg]
    have h1 : height (1:ℚ) = 1 := by simpa using height_nat (by decide : 0 < 1)
    omega
  have hub := quotient_first_bound hp hP hQ hd' (by omega) hB hh
  rw [hdeg] at hub
  exact ⟨_,Q,hdeg,hd'.symm.trans hdeg,hcop,hP,hQ,hh,quotient_finite hp hP hQ,
    le_antisymm hub (by omega)⟩

end ArithmeticDerivative.PartialQ
