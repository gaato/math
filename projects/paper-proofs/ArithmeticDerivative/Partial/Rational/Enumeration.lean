module

public import ArithmeticDerivative.Partial.Rational.Coefficients
public import NumberTheory.Computability.Fractions
public import Mathlib.Computability.RE
import Mathlib.Tactic.Positivity

/-! # Semideciding density by search in the separated locus -/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators

open NumberTheory (Fraction)
open ArithmeticDerivative.PartialQ (dp dp_eq)

variable {α : Type} [Primcodable α] {f : ℚ → ℚ} {g : α → ℚ}

private theorem partial_fraction {p : ℕ} (hp : p.Prime) (hg : Fraction g) :
    Fraction (fun a => partialD p (g a)) := by
  have h := hg
  obtain ⟨u,v,hu,hv,k⟩ := hg
  have he := NumberTheory.primrec_factorization hp
  have hr := NumberTheory.IntegerComputation.difference
    (he.comp (NumberTheory.IntegerComputation.absolute.comp hu)) (he.comp hv)
  refine ((h.mul (.integer hr)).mul (.const (p : ℚ)⁻¹)).of_eq fun a => ?_
  change g a * (↑(((u a).natAbs.factorization p : ℤ) - (v a).factorization p) : ℚ) *
    (p : ℚ)⁻¹ = dp p (g a)
  rw [dp_eq hp,div_eq_mul_inv]
  by_cases ha : g a = 0
  · simp [ha]
  have hv' : (v a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (k a).1.ne'
  have hu' : (u a : ℚ) ≠ 0 := fun heq => ha (by rw [(k a).2,heq,zero_div])
  have : Fact p.Prime := ⟨hp⟩
  rw [(k a).2,padicValRat.div hu' hv',padicValRat.of_nat,padicValRat.of_int,padicValInt,
    Nat.factorization_def _ hp,Nat.factorization_def _ hp]

theorem BuiltOn.fraction {S} (hf : BuiltOn S f) (hg : Fraction g) :
    Fraction (fun a => f (g a)) := by
  induction hf generalizing g with
  | scalar c => exact (Fraction.const c).mul hg
  | axis _ hp _ => exact partial_fraction hp hg
  | add _ _ u v => exact (u hg).add (v hg)
  | sub _ _ u v =>
    simpa [sub_eq_add_neg] using (u hg).add ((Fraction.const (-1)).mul (v hg))
  | comp _ _ u v => exact u (v hg)

theorem HomOn.fraction {S j} (hf : HomOn S j f) (hg : Fraction g) :
    Fraction (fun a => f (g a)) := by
  induction hf with
  | zero => exact .const 0
  | const c => exact .const c
  | op h => exact h.fraction hg
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

/-- Every positive rational occurs, with no need to test for coprimality. -/
def candidate (k : ℕ) : ℚ := ((k.unpair.1 + 1 : ℕ) : ℚ) / (k.unpair.2 + 1 : ℕ)

theorem candidate_pos (k : ℕ) : 0 < candidate k := by unfold candidate; positivity

theorem candidate_fraction {r : α → ℕ} (hr : Primrec r) :
    Fraction (fun a => candidate (r a)) :=
  ⟨_,_,NumberTheory.IntegerComputation.integer
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp hr))),
    Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp hr)), fun _ => ⟨Nat.succ_pos _,by
      simp [candidate]⟩⟩

theorem exists_candidate {q : ℚ} (hq : 0 < q) : ∃ k, candidate k = q := by
  refine ⟨Nat.pair (q.num.toNat - 1) (q.den - 1), ?_⟩
  have hn := Rat.num_pos.mpr hq
  have hv := q.den_pos
  rw [candidate,Nat.unpair_pair]
  dsimp only
  rw [Nat.sub_add_cancel (show 1 ≤ q.num.toNat by omega),Nat.sub_add_cancel hv,
    ← Int.cast_natCast,Int.toNat_of_nonneg hn.le,q.num_div_den]

private theorem search {P : α → ℕ → Prop}
    (h : PrimrecPred (fun x : α × ℕ => P x.1 x.2)) : REPred (fun a => ∃ k, P a k) := by
  classical
  have he : Partrec₂ (fun a k => Part.some (decide (P a k))) :=
    h.decide.to_comp.partrec
  refine (Partrec.rfind he).dom_re.of_eq fun a => ?_
  refine Nat.rfind_dom.trans ?_
  simp

private theorem allTests {s : Finset ℕ} {P : ℕ → α → Prop}
    (h : ∀ i ∈ s, PrimrecPred (P i)) : PrimrecPred fun a => ∀ i ∈ s, P i a := by
  induction s using Finset.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp
  | insert i s hi ih =>
    simpa using (h i (by simp)).and (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- It is enough to look for positive rational witnesses, since a dense
separated locus contains a point between zero and one. -/
theorem dense_candidates (I J : Finset ℕ) (F : ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ i ∈ I, ∀ j ∈ J, Hom j (F i j)) :
    Dense (Solutions I J F) ↔ ∃ k, candidate k ∈ Separated I J F := by
  rw [(classification I J F hf).1]
  constructor
  · intro h
    obtain ⟨x,hx,hpos,_⟩ := ((separated_dense_iff I J F hf).mpr h).exists_between zero_lt_one
    obtain ⟨k,rfl⟩ := exists_candidate hpos
    exact ⟨k,hx⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,(candidate_pos k).ne',hk⟩

/-- Semidecision for fixed finite systems with uniformly evaluable components. -/
theorem density_re (I J : Finset ℕ) (F : α → ℕ → ℕ → ℚ → ℚ)
    (hf : ∀ a, ∀ i ∈ I, ∀ j ∈ J, Hom j (F a i j))
    (he : ∀ i ∈ I, ∀ j ∈ J,
      Fraction (fun r : α × ℕ => F r.1 i j (candidate r.2))) :
    REPred fun a => Dense (Solutions I J (F a)) := by
  have h : REPred fun a => ∃ k, candidate k ∈ Separated I J (F a) := by
    apply search
    exact allTests fun i hi => allTests fun j hj => (he i hi j hj).zero
  exact h.of_eq fun a => (dense_candidates I J (F a) (hf a)).symm

namespace Branching.Level

variable {d j n : ℕ}

private theorem factors_fraction (s : Multiset (Operator d)) (hg : Fraction g) :
    Fraction fun a => (s.map fun f => f.val (g a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Fraction.const (α := α) 1)
  | @cons r s ih =>
    simpa only [Multiset.map_cons,Multiset.prod_cons] using (r.property.built.fraction hg).mul ih

theorem Basis.fraction (b : Basis d j n) {v : α → Fin n → ℤ} (hv : Primrec v)
    (hg : Fraction g) : Fraction (fun a => b.eval (v a) (g a)) := by
  suffices ∀ s : Finset (Fin n), Fraction (fun a =>
      ∑ k ∈ s, (v a k : ℚ) * monomialValue (b.terms k) (g a)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Fraction.const (α := α) 0)
  | insert k s hk ih =>
    have hc : Primrec (fun a => v a k) := (Primrec.fin_curry.mp hv).comp .id (.const k)
    simpa only [Finset.sum_insert hk,monomialValue] using
      ((Fraction.integer hc).mul (factors_fraction (b.terms k : Multiset (Operator d)) hg)).add ih

def Basis.dense (b : Basis d j n) (v : Fin n → ℤ) := Dense {x | b.eval v x = 0}

theorem Basis.dense_re (b : Basis d j n) : REPred b.dense := by
  have h := density_re {0} {j} (fun v _ _ => b.eval v)
    (by intro v _ _ k hk; rw [Finset.mem_singleton] at hk; subst k; exact b.hom v)
    (fun _ _ _ _ => b.fraction .fst (candidate_fraction .snd))
  exact h.of_eq fun v => by simp [Solutions,Basis.dense]

end Branching.Level
end ArithmeticDerivative.HigherOperators
