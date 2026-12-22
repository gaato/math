module

public import ArithmeticDerivative.Partial.Rational.QuotientSharp
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Attaining the quotient bound at a prescribed prime and both prescribed degrees

The numerator has distinct rational unit roots. Pairs of reciprocal roots
preserve the identity needed for the extra solution 1/p. The denominator
is proportional to 1 + X^m, normalized to 1 before scaling if m = 0.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Finset Polynomial

variable {p n m : ℕ} {s : Finset ℚ}

private def numerator (s : Finset ℚ) : ℚ[X] := ∏ a ∈ s, (X - C a)

private theorem insert_numerator {a : ℚ} (ha : a ∉ s) :
    numerator (insert a s) = (X - C a) * numerator s :=
  prod_insert ha

private def denominator (m : ℕ) : ℚ[X] := if m = 0 then 1 else X^m + C 1

private theorem denominator_unit (m : ℕ) : UnitEnds p (denominator m) ∧
    (denominator m).natDegree = m := by
  by_cases hm : m = 0
  · subst m
    simpa [denominator] using UnitEnds.of_const (p := p) padicNorm.one
  rw [denominator,ite_eq_right hm]
  refine ⟨⟨?_,?_,?_⟩,natDegree_X_pow_add_C⟩
  · intro i
    rw [coeff_add,coeff_X_pow,coeff_C]
    split_ifs <;> first | omega | simp
  · simp [coeff_X_pow,Ne.symm hm]
  · rw [leadingCoeff_X_pow_add_C (Nat.pos_of_ne_zero hm),padicNorm.one]

section

variable [hp : Fact p.Prime]

/-- Avoid both the old roots and their reciprocals. -/
private theorem fresh_pair (s : Finset ℚ) :
    ∃ a : ℚ, 1 < a ∧ padicNorm p a = 1 ∧ a ∉ s ∧ a⁻¹ ∉ s := by
  let u := fun k : ℕ => ((p * (k+1) + 1 : ℕ) : ℚ)
  have inj : Function.Injective u := by
    intro i j hij
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp.out.pos
      (Nat.succ.inj (Nat.cast_injective hij)))
  obtain ⟨k,hk⟩ := ((s.finite_toSet.preimage inj.injOn).union
    (s.finite_toSet.preimage (inv_injective.comp inj).injOn)).exists_notMem
  have ht : 1 < p * (k+1) + 1 := Nat.lt_add_of_pos_left (Nat.mul_pos hp.out.pos (Nat.succ_pos _))
  refine ⟨u k,by unfold u; exact_mod_cast ht,?_,fun h => hk (Or.inl h),fun h => hk (Or.inr h)⟩
  exact (padicNorm.nat_eq_one_iff _).mpr (fun h =>
    hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (k+1))).mp h))

/-- The last condition only matters for the extra solution at degree gap two. -/
private def rootConditions (p m : ℕ) (extra : Prop) (s : Finset ℚ) : Prop :=
  (∀ a ∈ s, padicNorm p a = 1 ∧ a^m + 1 ≠ 0) ∧
    (extra → (p:ℚ)^s.card * (numerator s).eval (p:ℚ)⁻¹ = -(numerator s).eval (p:ℚ))

private theorem add_pairs {extra : Prop} (hs : rootConditions p m extra s) (k : ℕ) :
    ∃ t : Finset ℚ, t.card = s.card + 2*k ∧ rootConditions p m extra t := by
  induction k with
  | zero => exact ⟨s,by simp,hs⟩
  | succ k ih =>
    obtain ⟨t,ht,hu,he⟩ := ih
    obtain ⟨a,ha,hv,hn,hi⟩ := fresh_pair (p := p) t
    have ap : 0 < a := zero_lt_one.trans ha
    have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hne : a⁻¹ ∉ insert a t := by
      simp only [mem_insert]
      exact not_or.mpr ⟨((inv_lt_one_of_one_lt₀ ha).trans ha).ne,hi⟩
    refine ⟨insert a⁻¹ (insert a t),?_,?_,?_⟩
    · rw [card_insert_of_notMem hne,card_insert_of_notMem hn]
      omega
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · refine ⟨?_,by positivity⟩
        rw [← one_div,padicNorm.div,padicNorm.one,hv,div_one]
      · exact ⟨hv,by positivity⟩
      · exact hu x hx
    · intro h
      rw [card_insert_of_notMem hne,card_insert_of_notMem hn,insert_numerator hne,
        insert_numerator hn]
      simp only [eval_mul,eval_sub,eval_X,eval_C]
      have pair : (p:ℚ)^2 * ((p:ℚ)⁻¹ - a⁻¹) * ((p:ℚ)⁻¹ - a) = (p-a⁻¹)*(p-a) := by
        field_simp
        ring
      rw [show t.card + 1 + 1 = t.card + 2 by omega,pow_add]
      linear_combination ((p:ℚ)^t.card * (numerator t).eval (p:ℚ)⁻¹) * pair +
        ((p:ℚ)-a⁻¹)*((p:ℚ)-a) * he h

/-- In even degree the exceptional case needs both 1 and -1. The
denominator is then even, so -1 causes no pole. -/
private theorem choose_roots (n m : ℕ) :
    ∃ s : Finset ℚ, s.card = n ∧ rootConditions p m (n=m+2) s := by
  have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rcases Nat.even_or_odd n with hn|hn
  · by_cases h : n = m+2
    · have hm : Even m := Nat.even_iff.mpr (by rw [Nat.even_iff] at hn; omega)
      have base : rootConditions p m (n=m+2) {1,-1} := by
        constructor
        · intro a ha
          simp only [mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl <;> norm_num [hm.neg_one_pow]
        · intro _
          norm_num [numerator]
          field_simp
          ring
      obtain ⟨s,hs,hu⟩ := add_pairs base (m/2)
      norm_num at hs
      rw [Nat.even_iff] at hm
      exact ⟨s,by omega,hu⟩
    · have base : rootConditions p m (n=m+2) ∅ := ⟨by simp,fun e => (h e).elim⟩
      obtain ⟨s,hs,hu⟩ := add_pairs base (n/2)
      rw [card_empty] at hs
      rw [Nat.even_iff] at hn
      exact ⟨s,by omega,hu⟩
  · have base : rootConditions p m (n=m+2) {1} := by
      constructor
      · intro a ha
        rw [mem_singleton.mp ha]
        norm_num
      · intro _
        simp [numerator]
        field_simp
    obtain ⟨s,hs,hu⟩ := add_pairs base (n/2)
    rw [card_singleton] at hs
    obtain ⟨k,hk⟩ := hn
    exact ⟨s,by omega,hu⟩

private theorem numerator_unit (h : ∀ a ∈ s, padicNorm p a = 1) :
    UnitEnds p (numerator s) := by
  induction s using Finset.induction_on with
  | empty => simpa [numerator] using UnitEnds.of_const (p := p) padicNorm.one
  | @insert a s ha ih =>
    rw [insert_numerator ha,sub_eq_add_neg,← map_neg]
    exact (UnitEnds.of_monic_linear ((padicNorm.neg _).trans (h a (mem_insert_self ..)))).mul
      (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Scale the reciprocal denominator to agree with the numerator at p.
Using 1 in degree zero avoids treating 2 as a unit when p = 2. -/
private theorem scale_denominator {P : ℚ[X]} (hP : UnitEnds p P) (m : ℕ) :
    ∃ Q : ℚ[X], UnitEnds p Q ∧ Q.natDegree = m ∧ Q.eval (p:ℚ) = P.eval (p:ℚ) ∧
      (p:ℚ)^m * Q.eval (p:ℚ)⁻¹ = P.eval (p:ℚ) ∧
      ∀ a : ℚ, a^m + 1 ≠ 0 → Q.eval a ≠ 0 := by
  obtain ⟨hw,hd⟩ := denominator_unit (p := p) m
  have hv : 0 < padicValRat p (p:ℚ) := by rw [padicValRat.self hp.out.one_lt]; decide
  have hu := hw.unit_eval hv
  have hn := (val_unit hu).1
  let c := P.eval (p:ℚ) / (denominator m).eval (p:ℚ)
  have hc : padicNorm p c = 1 := by
    unfold c
    rw [padicNorm.div,hP.unit_eval hv,hu,div_one]
  have hc' := (val_unit hc).1
  have eq : c * (denominator m).eval (p:ℚ) = P.eval (p:ℚ) := div_mul_cancel₀ _ hn
  refine ⟨C c * denominator m,(UnitEnds.of_const hc).mul hw,?_,?_,?_,?_⟩
  · rw [natDegree_C_mul hc',hd]
  · rw [eval_mul,eval_C,eq]
  · have ht : (p:ℚ)^m * (denominator m).eval (p:ℚ)⁻¹ = (denominator m).eval (p:ℚ) := by
      have hne := Nat.cast_ne_zero (R := ℚ) |>.mpr hp.out.ne_zero
      by_cases hm : m = 0
      · simp [denominator,hm]
      · simp [denominator,hm,inv_pow,mul_add,pow_ne_zero _ hne,add_comm]
    rw [eval_mul,eval_C,mul_left_comm,ht,eq]
  · intro a ha
    rw [eval_mul,eval_C]
    apply mul_ne_zero hc'
    by_cases hm : m = 0
    · simp [denominator,hm]
    · simpa [denominator,hm] using ha

private theorem extra_solutions {P Q : ℚ[X]} (hP : UnitEnds p P)
    (he : Q.eval (p:ℚ) = P.eval (p:ℚ))
    (hr : (p:ℚ)^m * Q.eval (p:ℚ)⁻¹ = P.eval (p:ℚ)) :
    (p:ℚ) ∈ quotientFiber p P Q ∧
      ((p:ℚ)^(m+2) * P.eval (p:ℚ)⁻¹ = -P.eval (p:ℚ) → (p:ℚ)⁻¹ ∈ quotientFiber p P Q) := by
  have hv := padicValRat.self hp.out.one_lt
  have hu := hP.unit_eval (show 0 < padicValRat p (p:ℚ) by rw [hv]; decide)
  have hn := (val_unit hu).1
  have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨⟨he.symm ▸ hn,?_⟩,fun h => ?_⟩
  · rw [dp_eq hp.out,hv,he,div_self hn,Int.cast_one,mul_one,div_self hp']
  · have hq : Q.eval (p:ℚ)⁻¹ ≠ 0 := fun hq => hn (by rw [← hr,hq,mul_zero])
    refine ⟨hq,?_⟩
    rw [dp_eq hp.out,padicValRat.inv,hv,Int.cast_neg,Int.cast_one,eq_div_iff hq]
    rw [← hr,pow_add] at h
    field_simp
    rw [← one_div] at h
    exact mul_left_cancel₀ (pow_ne_zero m hp') (by linear_combination -h)

private theorem count_witnesses (S : Set ℚ) (hf : S.Finite)
    (hu : ∀ a ∈ s, padicNorm p a = 1) (sub : (s : Set ℚ) ⊆ S)
    (hpS : (p:ℚ) ∈ S) (hi : s.card = m+2 → (p:ℚ)⁻¹ ∈ S) :
    s.card + (if s.card = m+2 then 2 else 1) ≤ S.ncard := by
  have hv := padicValRat.self hp.out.one_lt
  have hvi : padicValRat p (p:ℚ)⁻¹ = -1 := by rw [padicValRat.inv,hv]
  have hp' : (p:ℚ) ∉ s := fun h => by
    have := (val_unit (hu _ h)).2
    omega
  have hin : (p:ℚ)⁻¹ ∉ insert (p:ℚ) (s : Set ℚ) := by
    rintro (he|hs)
    · rw [he,hv] at hvi
      contradiction
    · have := (val_unit (hu _ hs)).2
      omega
  have hsub := Set.insert_subset hpS sub
  split
  · rename_i he
    have h := Set.ncard_le_ncard (Set.insert_subset (hi he) hsub) hf
    rw [Set.ncard_insert_of_notMem hin (s.finite_toSet.insert _),
      Set.ncard_insert_of_notMem hp' s.finite_toSet,Set.ncard_coe_finset] at h
    exact h
  · have h := Set.ncard_le_ncard hsub hf
    rwa [Set.ncard_insert_of_notMem hp' s.finite_toSet,Set.ncard_coe_finset] at h

end

/-- For each fixed prime both bounds are sharp in every allowed pair
of degrees. The rational function can be chosen in lowest terms. -/
theorem quotient_sharp (hp : p.Prime) (n m : ℕ) (hd : n ≠ m+1) :
    ∃ P Q : ℚ[X], P.natDegree = n ∧ Q.natDegree = m ∧ IsCoprime P Q ∧
      UnitEnds p P ∧ UnitEnds p Q ∧ (quotientFiber p P Q).Finite ∧
      (quotientFiber p P Q).ncard = n + if n = m+2 then 2 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs,hu,hsym⟩ := choose_roots (p := p) n m
  have hdeg : (numerator s).natDegree = n := by
    rw [numerator,natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp [hs]
  have hP := numerator_unit (p := p) (s := s) (fun a ha => (hu a ha).1)
  obtain ⟨Q,hQ,hq,he,hr,hpole⟩ := scale_denominator hP m
  have hn (a : ℚ) (ha : a ∈ s) := hpole a (hu a ha).2
  have cop : IsCoprime (numerator s) Q := by
    apply IsCoprime.prod_left
    intro a ha
    rw [(irreducible_X_sub_C a).coprime_iff_not_dvd,dvd_iff_isRoot]
    exact hn a ha
  obtain ⟨hf,hc⟩ := quotient_bound hp hP hQ (by rwa [hdeg,hq])
  rw [hdeg,hq] at hc
  refine ⟨_,Q,hdeg,hq,cop,hP,hQ,hf,le_antisymm hc ?_⟩
  obtain ⟨hpS,hi⟩ := extra_solutions hP he hr
  rw [← hs]
  refine count_witnesses _ hf (fun a ha => (hu a ha).1) ?_ hpS (fun h => hi ?_)
  · intro a ha
    have hz := (val_unit (hu a ha).1).2
    have heval : (numerator s).eval a = 0 := by
      rw [numerator,eval_prod]
      exact prod_eq_zero (show a ∈ s from ha) (by simp)
    exact ⟨hn a ha,by rw [heval,zero_div,dp_eq hp a,hz]; simp⟩
  · have h' := hsym (hs.symm.trans h)
    rwa [h] at h'


end ArithmeticDerivative.PartialQ
