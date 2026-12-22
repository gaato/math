module

public import NumberTheory.Distribution.DyadicGaps.Finite
import Mathlib.Tactic.Linarith

/-!
# Deleting points from a gap sample

Removing one point loses at most two consecutive links. Comparing
both a predicate and its complement controls the change of any
selected count, independently of the length of the links.
-/

@[expose] public section
namespace NumberTheory.Distribution.DyadicGaps

open Finset

variable {s t : Finset ℕ} {i j : ℕ}

theorem next_iff (h : 0 < j) :
    i ∈ starts s ∧ gap s i = j ↔
    i ∈ s ∧ i+j ∈ s ∧ ∀ r ∈ Ico 1 j, i+r ∉ s := by
  constructor
  · rintro ⟨hi,he⟩
    obtain ⟨h₁,h₂,h₃⟩ := following_spec hi
    unfold gap at he
    refine ⟨(mem_filter.mp hi).1,by rwa [show i+j = following s i by omega],?_⟩
    intro r hr hm
    obtain ⟨_,_⟩ := mem_Ico.mp hr
    have := h₃ _ hm (by omega)
    omega
  rintro ⟨hi,hj,he⟩
  have ht : i ∈ starts s := mem_filter.mpr ⟨hi,i+j,mem_filter.mpr ⟨hj,by omega⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := following_spec ht
  have hu := h₃ _ hj (by omega)
  refine ⟨ht,?_⟩
  unfold gap
  by_contra hn
  apply he (following s i-i) (mem_Ico.mpr (by omega))
  rwa [show i+(following s i-i) = following s i by omega]

theorem retained (h : t ⊆ s) (hi : i ∈ starts s) (ht : i ∈ t) (hj : following s i ∈ t) :
    i ∈ starts t ∧ gap t i = gap s i := by
  obtain ⟨_,h₁,h₂⟩ := following_spec hi
  have hu : i ∈ starts t := mem_filter.mpr ⟨ht,_,mem_filter.mpr ⟨hj,h₁⟩⟩
  obtain ⟨h₃,h₄,h₅⟩ := following_spec hu
  have he := le_antisymm (h₅ _ hj h₁) (h₂ _ (h h₃) h₄)
  exact ⟨hu,by rw [gap,gap,he]⟩

private theorem lost (h : t ⊆ s) (P : ℕ → Prop) [DecidablePred P] :
    ((starts s).filter (fun i => P (gap s i))).card ≤
      ((starts t).filter (fun i => P (gap t i))).card + 2*(s \ t).card := by
  let U := (starts s).filter fun i => following s i ∉ t
  have hu : U.card ≤ (s \ t).card := by
    apply card_le_card_of_injOn (following s) _ (following_injective.mono (filter_subset ..))
    intro i hi
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨(following_spec hi').1,hi''⟩
  have hs : (starts s).filter (fun i => P (gap s i)) ⊆
      (starts t).filter (fun i => P (gap t i)) ∪ (s \ t) ∪ U := by
    intro i hi
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    simp only [mem_union]
    by_cases ht : i ∈ t
    · by_cases hj : following s i ∈ t
      · obtain ⟨hi₁,hi₂⟩ := retained h hi' ht hj
        exact Or.inl (Or.inl (mem_filter.mpr ⟨hi₁,by rwa [hi₂]⟩))
      exact Or.inr (mem_filter.mpr ⟨hi',hj⟩)
    exact Or.inl (Or.inr (mem_sdiff.mpr ⟨(mem_filter.mp hi').1,ht⟩))
  have h₁ := (card_le_card hs).trans (card_union_le ..)
  have h₂ := card_union_le ((starts t).filter (fun i => P (gap t i))) (s \ t)
  omega

theorem deletion (h : t ⊆ s) (P : ℕ → Prop) [DecidablePred P] :
    |(((starts s).filter (fun i => P (gap s i))).card:ℝ) -
      ((starts t).filter (fun i => P (gap t i))).card| ≤ 2*((s \ t).card:ℝ) := by
  have h₁ := lost h P
  have h₂ := lost h (fun d => ¬P d)
  have h₃ := card_filter_add_card_filter_not (s := starts t) (fun i => P (gap t i))
  have h₄ := card_filter_add_card_filter_not (s := starts s) (fun i => P (gap s i))
  have h₅ : (starts t).card ≤ (starts s).card := by
    rw [card_starts,card_starts]
    exact Nat.sub_le_sub_right (card_le_card h) _
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor
  · exact_mod_cast (show ((starts t).filter (fun i => P (gap t i))).card ≤
      ((starts s).filter (fun i => P (gap s i))).card + 2*(s \ t).card by omega)
  exact_mod_cast (show ((starts s).filter (fun i => P (gap s i))).card ≤
    2*(s \ t).card + ((starts t).filter (fun i => P (gap t i))).card by omega)

end NumberTheory.Distribution.DyadicGaps
