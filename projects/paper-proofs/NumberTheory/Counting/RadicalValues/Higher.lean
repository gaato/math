module

public import NumberTheory.Counting.RadicalValues.Grouping
public import NumberTheory.Counting.RadicalValues.Fibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction for values with small radical and bounded power fibres
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid PowerNeighbours

variable {f : ℕ → ℕ} {X Y K L T D : ℕ}

/-- Only finitely many exponents are needed for any fixed error. -/
structure PowerBounds (f : ℕ → ℕ) (L T D : ℕ) : Prop where
  residue : ∀ m ∈ Icc 1 T, (classes f m).card ≤ D
  power : ∀ k ∈ Icc 1 T, ∀ e ∈ Icc 2 L, (powers f T k e).card ≤ D

private def atIndex (f : ℕ → ℕ) (K L T m : ℕ) :=
  congruences f K m ∪ (Icc 2 L).biUnion (powers f T m)

private theorem atIndex_bound (h : PowerBounds f L T D) {m : ℕ}
    (hm : m ∈ Icc 1 T) (hr : radical m ≤ K) :
    (atIndex f K L T m).card * radical m ≤ K*((2+L)*D) := by
  have hc := (congruence_bound (f := f) (mem_Icc.mp hm).1 hr).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.residue m hm)))
  have hp : ((Icc 2 L).biUnion (powers f T m)).card ≤ L*D := by
    apply (card_biUnion_le_card_mul _ _ _ (h.power m hm)).trans
    exact Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
  apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
  rw [add_mul]
  exact (Nat.add_le_add hc (Nat.mul_le_mul hp hr)).trans_eq (by ring)

/-- Either a congruence in a short interval or a pure power with a
coefficient of small radical. Both are charged to the same index m. -/
theorem PowerBounds.count (h : PowerBounds f L T D)
    (hg : ∀ n ∈ Icc 1 X, n ≤ f n ∧ f n ≤ T)
    (hc : ∀ n ∈ inputs f X Y, Covered n (f n) K L) :
    ((inputs f X Y).card:ℝ) ≤ K*↑((2+L)*D)*mass T := by
  let S := (Icc 1 T).filter fun m => radical m ≤ K
  have hs : S ⊆ Icc 1 (T^4) :=
    (filter_subset ..).trans (Icc_subset_Icc_right (Nat.le_pow (by decide)))
  have sub : inputs f X Y ⊆ S.biUnion (atIndex f K L T) := by
    intro n hn
    have he := hc n hn
    have hi := (mem_filter.mp hn).1
    obtain ⟨hg,hu⟩ := hg n hi
    have hp : 0 < n := (mem_Icc.mp hi).1
    have hpos : 0 < f n := hp.trans_le hg
    have mem (m : ℕ) (hd : m ∣ f n) (hm : radical m ≤ K) : m ∈ S :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hpos,
        (Nat.le_of_dvd hpos hd).trans hu⟩,hm⟩
    apply mem_biUnion.mpr
    rcases he with
      ⟨m,hd,hm,hl⟩|⟨k,p,e,_,hk,_,_,he,he',hf⟩
    · exact ⟨m,mem m hd hm,mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le (Nat.radical_pos m)).mpr hl⟩,hd⟩))⟩
    have hu' : n ≤ T := hg.trans hu
    exact ⟨k,mem k ⟨_,hf⟩ hk,mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨e,mem_Icc.mpr ⟨he,he'⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu'⟩,p,hf⟩⟩))⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  exact union_cost hs fun m hm => atIndex_bound h (mem_filter.mp hm).1 (mem_filter.mp hm).2

end NumberTheory.Counting.RadicalValues
