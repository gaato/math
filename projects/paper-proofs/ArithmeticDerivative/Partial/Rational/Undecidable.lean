module

public import ArithmeticDerivative.Partial.Rational.Enumeration
public import NumberTheory.Computability.Halting
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # A fixed depth-four problem complete for recursively enumerable sets

The external hypothesis is Sun's nine-variable representation, in the
two directions of Theorem 1.1(i). The choice of a halting problem, the
reduction to the coefficient vector and semidecision are internal.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

open NumberTheory.Halting (stops)
open Polynomial

/-- The implications (1.2) and (1.3) in Z.-W. Sun, arXiv:1704.03504v7.
Only the last variable is constrained in the first implication. -/
def SunRepresentation (A : ℕ → Prop) : Prop :=
  ∃ P : MvPolynomial (Fin 10) ℤ, ∀ a : ℕ,
    ((∃ z : Fin 9 → ℤ, 0 ≤ z 8 ∧ MvPolynomial.eval (Fin.cases (a : ℤ) z) P = 0) → A a) ∧
    (A a → ∀ Z : ℤ, 0 < Z → ∃ z : Fin 9 → ℤ,
      (∀ i, Z ≤ z i) ∧ MvPolynomial.eval (Fin.cases (a : ℤ) z) P = 0)

def Sun : Prop := ∀ A : ℕ → Prop, REPred A → SunRepresentation A

theorem exists_expression {k} (P : MvPolynomial (Fin k) ℤ) :
    ∃ f : Expr k, ∀ z, f.value z = MvPolynomial.eval z P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.lit a, fun z => (MvPolynomial.eval_C _).symm⟩
  | add _ _ u v =>
    obtain ⟨f,hf⟩ := u
    obtain ⟨g,hg⟩ := v
    exact ⟨f.add g, fun z => by rw [Expr.value,hf,hg,map_add]⟩
  | mul_X _ i h =>
    obtain ⟨f,hf⟩ := h
    exact ⟨f.mul (.var i), fun z => by
      rw [Expr.value,hf,Expr.value,map_mul,MvPolynomial.eval_X]⟩

theorem SunRepresentation.positive {A : ℕ → Prop} (h : SunRepresentation A) :
    ∃ f : Expr 10, ∀ a, A a ↔ positiveZero f a := by
  obtain ⟨P,H⟩ := h
  obtain ⟨f,hf⟩ := exists_expression P
  refine ⟨f, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨z,hz,he⟩ := (H a).2 ha 1 zero_lt_one
    exact ⟨z,fun i => hz i,(hf _).trans he⟩
  · rintro ⟨z,hz,he⟩
    exact (H a).1 ⟨z,(hz 8).le,(hf _).symm.trans he⟩

variable {d j n : ℕ}

def specialize (P : Fin n → ℤ[X]) (a : ℕ) : Fin n → ℤ := fun k => (P k).eval (a : ℤ)

theorem fixedVectorOfSlots {k l : ℕ} (e : Fin k ↪ Word l) {A : ℕ → Prop}
    (h : ∃ f : Expr (k+1), ∀ a, A a ↔ positiveZero f a) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis (l+2) j n) (P : Fin n → ℤ[X]),
      Primrec (specialize P) ∧ ∀ a, (b.dense (specialize P a) ↔ A a) ∧
        ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬A a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨j,hj,F,hF,he⟩ := fixedDegreeOfSlots e (A := {a | A a}) f hf
  obtain ⟨n,b,P,hP⟩ := hF.coefficients
  refine ⟨j,hj,n,b,P,NumberTheory.IntegerComputation.vector P,fun a => ?_⟩
  have e := he a
  rw [hP] at e
  exact e

theorem fixedVector {A : ℕ → Prop} (h : SunRepresentation A) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis 4 j n) (P : Fin n → ℤ[X]),
      Primrec (specialize P) ∧ ∀ a, (b.dense (specialize P a) ↔ A a) ∧
        ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬A a) :=
  fixedVectorOfSlots (slots (n := 2) (by decide)) h.positive

/-- Semidecidability and hardness under many-one reductions. -/
structure Complete {α : Type} [Primcodable α] (p : α → Prop) : Prop where
  enumerable : REPred p
  hard : ∀ q : ℕ → Prop, REPred q → q ≤₀ p
  undecidable : ¬ComputablePred p
  no_complement : ¬REPred (fun a => ¬p a)

private theorem complete {α : Type} [Primcodable α] {p : α → Prop}
    (h : REPred p) (r : stops ≤₀ p) : Complete p := by
  refine ⟨h,fun _ hq => (NumberTheory.Halting.complete hq).trans r,?_,
    NumberTheory.Halting.not_re_of_reduction r⟩
  exact fun hc => NumberTheory.Halting.undecidable
    (ComputablePred.computable_of_manyOneReducible r hc)

/-- Both input formats are complete as soon as the halting representation fits. -/
theorem fixedCompleteOfSlots {k l : ℕ} (e : Fin k ↪ Word l)
    (h : ∃ f : Expr (k+1), ∀ a, stops a ↔ positiveZero f a) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis (l+2) j n) (P : Fin n → ℤ[X]),
      Complete b.dense ∧ Complete (fun a => b.dense (specialize P a)) ∧
      ∀ a, ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬stops a) := by
  obtain ⟨j,hj,n,b,P,hp,e⟩ := fixedVectorOfSlots e h
  refine ⟨j,hj,n,b,P,complete b.dense_re ⟨_,hp.to_comp,fun a => (e a).1.symm⟩,
    complete (NumberTheory.Halting.enumerable.of_eq fun a => (e a).1.symm)
      ⟨id,Computable.id,fun a => (e a).1.symm⟩, fun a => (e a).2⟩

/-- A single polynomial representing the halting set suffices. Both input
formats give complete problems for the same operators and positive degree. -/
theorem fixedComplete (h : SunRepresentation stops) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis 4 j n) (P : Fin n → ℤ[X]),
      Complete b.dense ∧ Complete (fun a => b.dense (specialize P a)) ∧
      ∀ a, ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬stops a) :=
  fixedCompleteOfSlots (slots (n := 2) (by decide)) h.positive

theorem fixedUndecidable (sun : Sun) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis 4 j n) (P : Fin n → ℤ[X]),
      ¬ComputablePred b.dense ∧ ¬ComputablePred (fun a => b.dense (specialize P a)) := by
  obtain ⟨j,hj,n,b,P,hv,hp,_⟩ := fixedComplete (sun stops NumberTheory.Halting.enumerable)
  exact ⟨j,hj,n,b,P,hv.undecidable,hp.undecidable⟩

end ArithmeticDerivative.HigherOperators.Branching.Level
