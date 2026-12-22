module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-! # The halting set on natural number codes and many-one reductions -/

@[expose] public section
namespace NumberTheory.Halting

open Denumerable Encodable Nat.Partrec

def stops (a : ℕ) := ((ofNat Code a).eval 0).Dom

theorem enumerable : REPred stops := by
  have h := ComputablePred.halting_problem_re 0
  unfold REPred at h ⊢
  exact h.comp (Primrec.ofNat Code).to_comp

theorem undecidable : ¬ComputablePred stops := by
  have h : (fun c : Code => (c.eval 0).Dom) ≤₀ stops :=
    ⟨encode,Primrec.encode.to_comp,fun c => by simp [stops]⟩
  exact fun hc => ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible h hc)

/-- Compile a partial search into a program that ignores its second input. -/
theorem complete {p : ℕ → Prop} (h : REPred p) : p ≤₀ stops := by
  unfold REPred at h
  have g : Partrec (fun k : ℕ =>
      (Part.assert (p k.unpair.1) fun _ => Part.some ()).map (fun _ => (0 : ℕ))) :=
    (h.map (Computable.const 0).to₂).comp (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp g)
  refine ⟨fun a => encode (c.curry a),
    (Primrec.encode.comp (Code.primrec₂_curry.comp (.const c) .id)).to_comp, ?_⟩
  intro a
  simp [stops,Code.eval_curry,hc,Nat.unpair_pair,Part.dom_iff_mem]

theorem not_re_of_reduction {α : Type} [Primcodable α] {q : α → Prop}
    (h : stops ≤₀ q) : ¬REPred (fun a => ¬q a) := by
  obtain ⟨f,hf,e⟩ := h
  intro hq
  apply undecidable
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨enumerable, ?_⟩
  have hn : REPred (fun a => ¬q (f a)) := by
    unfold REPred at hq ⊢
    exact hq.comp hf
  exact hn.of_eq fun a => not_congr (e a).symm

end NumberTheory.Halting
