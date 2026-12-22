module

public import ArithmeticDerivative.Partial.Rational.Families
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring

/-! # From a family of homogeneous expressions to a fixed coefficient vector -/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

open Polynomial

variable {d i j n : ℕ}

/-- Each variable of the form stands for one fixed allowed operator. -/
abbrev Operator (d : ℕ) := {f : ℚ → ℚ // Op d f}

/-- A fixed finite collection of operators, with every degree-`j` monomial
listed exactly once, including those with identically zero coefficient. -/
structure Basis (d j n : ℕ) where
  operators : Finset (Operator d)
  terms : Fin n ↪ Sym (Operator d) j
  complete : ∀ t, t ∈ Set.range terms ↔ ∀ f ∈ t, f ∈ operators

def monomialValue (t : Sym (Operator d) j) (x : ℚ) : ℚ :=
  ((t : Multiset (Operator d)).map (fun f => f.val x)).prod

def Basis.eval (b : Basis d j n) (v : Fin n → ℤ) (x : ℚ) : ℚ :=
  ∑ k, (v k : ℚ) * monomialValue (b.terms k) x

private def Expanded (d j : ℕ) (F : ℕ → ℚ → ℚ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (m : ι → Sym (Operator d) j) (c : ι → ℤ[X]),
    ∀ a x, F a x = ∑ k ∈ s, ↑((c k).eval (a : ℤ) : ℤ) * monomialValue (m k) x

private theorem expand {F} (h : Family d j F) : Expanded d j F := by
  induction h with
  | lit z =>
    refine ⟨Unit, {()}, fun _ => Sym.nil, fun _ => C z, ?_⟩
    simp [monomialValue]
  | param =>
    refine ⟨Unit, {()}, fun _ => Sym.nil, fun _ => X, ?_⟩
    simp [monomialValue]
  | @op f hf =>
    refine ⟨Unit, {()}, fun _ => Sym.mk {⟨f,hf⟩} rfl, fun _ => 1, ?_⟩
    intro a x
    simp only [Finset.sum_singleton, eval_one, Int.cast_one, one_mul]
    change f x = (Multiset.map (fun g : Operator d => g.val x) {⟨f,hf⟩}).prod
    simp
  | add _ _ u v =>
    obtain ⟨α,s,m,c,hc⟩ := u
    obtain ⟨β,t,r,b,hb⟩ := v
    refine ⟨α ⊕ β, s.disjSum t, Sum.elim m r, Sum.elim c b, ?_⟩
    intro a x
    dsimp only
    rw [hc,hb,Finset.sum_disjSum]
    rfl
  | mul _ _ u v =>
    obtain ⟨α,s,m,c,hc⟩ := u
    obtain ⟨β,t,r,b,hb⟩ := v
    refine ⟨α × β, s ×ˢ t, fun k => (m k.1).append (r k.2),
      fun k => c k.1 * b k.2, ?_⟩
    intro a x
    dsimp only
    rw [hc,hb,Finset.sum_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [eval_mul, Int.cast_mul, monomialValue, Sym.coe_append, Multiset.map_add,
      Multiset.prod_add]
    ring

/-- Collect like terms and fill in missing monomials by the zero polynomial.
The operator list and the indexing of its monomials do not depend on the parameter. -/
theorem Family.coefficients {F} (h : Family d j F) :
    ∃ (n : ℕ) (b : Basis d j n) (P : Fin n → ℤ[X]), ∀ a,
      F a = b.eval (fun k => (P k).eval (a : ℤ)) := by
  classical
  obtain ⟨ι,s,m,c,he⟩ := expand h
  let S := s.biUnion fun k => (m k : Multiset (Operator d)).toFinset
  let T := S.sym j
  have hT : ∀ k ∈ s, m k ∈ T := by
    intro k hk
    exact Finset.mem_sym_iff.mpr fun f hf => Finset.mem_biUnion.mpr
      ⟨k,hk,Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hf)⟩
  let e := T.equivFin.symm
  let t : Fin T.card ↪ Sym (Operator d) j :=
    ⟨fun k => (e k).val, Subtype.val_injective.comp e.injective⟩
  have ht : ∀ u, u ∈ Set.range t ↔ ∀ f ∈ u, f ∈ S := by
    intro u
    rw [← Finset.mem_sym_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact (e k).property
    · intro hu
      exact ⟨e.symm ⟨u,hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)⟩
  let p := fun u => ∑ k ∈ s with m k = u, c k
  refine ⟨T.card, ⟨S,t,ht⟩, fun k => p (t k), fun a => ?_⟩
  funext x
  let g := fun u => (↑((p u).eval (a : ℤ) : ℤ) : ℚ) * monomialValue u x
  rw [he, ← Finset.sum_fiberwise_of_maps_to hT]
  calc
    _ = ∑ u ∈ T, g u := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [g,p,eval_finsetSum,Int.cast_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = ∑ u : T, g u.val := by rw [Finset.univ_eq_attach,Finset.sum_attach]
    _ = _ := (e.sum_comp fun u : T => g u.val).symm

private theorem factors_family (s : Multiset (Operator d)) :
    Family d s.card (fun _ x => (s.map fun f => f.val x).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using Family.lit (d := d) 1
  | @cons f s ih =>
    simpa only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, mul_comm] using
      ih.mul (.op f.property)

/-- Every input vector has the assigned degree, even when all coefficients vanish. -/
theorem Basis.family (b : Basis d j n) (v : Fin n → ℤ) :
    Family d j (fun _ => b.eval v) := by
  classical
  suffices ∀ s : Finset (Fin n), Family d j (fun _ x =>
      ∑ k ∈ s, (v k : ℚ) * monomialValue (b.terms k) x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have z : ∀ k, Family d k (fun _ _ => 0) := by
      intro k
      induction k with
      | zero => simpa using Family.lit (d := d) 0
      | succ k ih => simpa using ih.mul (.op .ident)
    simpa using z j
  | insert k s hk ih =>
    have hf : Family d j (fun _ => monomialValue (b.terms k)) := by
      have he := factors_family (b.terms k : Multiset (Operator d))
      rwa [Sym.card_coe] at he
    have hc := (Family.lit (v k)).mul hf
    rw [zero_add] at hc
    simpa only [Finset.sum_insert hk] using hc.add ih

theorem Basis.hom (b : Basis d j n) (v : Fin n → ℤ) : Hom j (b.eval v) :=
  (b.family v).hom 0

end ArithmeticDerivative.HigherOperators.Branching.Level
