module

public import NumberTheory.Distribution.DyadicGaps.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap counts under translations and cuts
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps
open Finset
open scoped Classical


variable {s t : Finset ℕ}

def hits (P : ℕ → Prop) (s : Finset ℕ) : ℝ :=
  ((starts s).filter fun i => P (gap s i)).card

theorem hits_le (P : ℕ → Prop) (s t : Finset ℕ) :
    |hits P s - hits P t| ≤ 2 * ((s.card:ℝ) - t.card) + 4 * (t \ s).card := by
  have h₁ := deletion (inter_subset_left (s₁ := s) (s₂ := t)) P
  have h₂ := deletion (inter_subset_right (s₁ := s) (s₂ := t)) P
  have he : (s \ (s ∩ t)).card + t.card = s.card + (t \ s).card := by
    have hs : s \ (s ∩ t) = s \ t := by ext; simp
    rw [hs]
    have ha := card_sdiff_add_card_inter s t
    have hb := card_sdiff_add_card_inter t s
    rw [inter_comm] at hb
    omega
  have ht : t \ (s ∩ t) = t \ s := by ext; simp
  rw [ht] at h₂
  have he' : ((s \ (s ∩ t)).card:ℝ) + t.card = s.card + ((t \ s).card:ℝ) := by
    exact_mod_cast he
  unfold hits
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem hits_shift (P : ℕ → Prop) (s : Finset ℕ) (v : ℕ) :
    hits P (s.image (· + v)) = hits P s := by
  let u := s.image (· + v)
  have sh (i : ℕ) : i+v ∈ u ↔ i ∈ s := by simp [u]
  have hs (i : ℕ) : i+v ∈ starts u ↔ i ∈ starts s := by
    simp only [starts,mem_filter,sh,filter_nonempty_iff]
    simp [u]
  have hg (i : ℕ) (hi : i ∈ starts s) : gap u (i+v) = gap s i := by
    obtain ⟨hi',hi'',h₁⟩ := following_spec hi
    obtain ⟨hj',hj'',h₂⟩ := following_spec ((hs i).mpr hi)
    obtain ⟨b,hb,he⟩ := mem_image.mp hj'
    have := h₁ b hb (by omega)
    have := h₂ _ ((sh _).mpr hi') (by omega)
    unfold gap
    omega
  have eq : (starts u).filter (fun i => P (gap u i)) =
      ((starts s).filter fun i => P (gap s i)).image (· + v) := by
    ext x
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,hp⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      have hi := (hs i).mp hx
      exact ⟨i,⟨hi,by rwa [← hg i hi]⟩,rfl⟩
    rintro ⟨i,⟨hi,hp⟩,rfl⟩
    exact ⟨(hs i).mpr hi,by rwa [hg i hi]⟩
  unfold hits
  rw [eq,card_image_of_injective _ (fun i j h => Nat.add_right_cancel h)]

private theorem hits_add_le (P : ℕ → Prop) (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    hits P s + hits P t ≤ hits P (s ∪ t) := by
  let U (s : Finset ℕ) := (starts s).filter fun i => P (gap s i)
  have hu : U s ∪ U t ⊆ U (s ∪ t) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨hj,hij,hj'⟩ := following_spec hi
      have hu : i ∈ starts (s ∪ t) :=
        mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hi).1,_,mem_filter.mpr
          ⟨mem_union_left _ hj,hij⟩⟩
      obtain ⟨hx,hix,hle⟩ := following_spec hu
      have hx' : following (s ∪ t) i ∈ s := (mem_union.mp hx).resolve_right
        fun hn => (h _ hj _ hn).not_ge (hle _ (mem_union_left _ hj) hij)
      exact mem_filter.mpr ⟨hu,by
        rw [← (retained subset_union_left hu (mem_filter.mp hi).1 hx').2]; exact hp⟩
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,hij,_⟩ := following_spec hi
    have hu : i ∈ starts (s ∪ t) :=
      mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp hi).1,_,mem_filter.mpr
        ⟨mem_union_right _ hj,hij⟩⟩
    obtain ⟨hx,hix,_⟩ := following_spec hu
    have hx' : following (s ∪ t) i ∈ t := (mem_union.mp hx).resolve_left
      fun hn => (h _ hn _ (mem_filter.mp hi).1).asymm hix
    exact mem_filter.mpr ⟨hu,by
      rw [← (retained subset_union_right hu (mem_filter.mp hi).1 hx').2]; exact hp⟩
  have hd : Disjoint (U s) (U t) := disjoint_left.mpr fun i hi hj =>
    (h i (mem_filter.mp (mem_filter.mp hi).1).1 i
      (mem_filter.mp (mem_filter.mp hj).1).1).false
  have hle := card_le_card hu
  rw [card_union_of_disjoint hd] at hle
  unfold hits
  exact_mod_cast hle

theorem hits_split (P : ℕ → Prop) (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    |hits P (s ∪ t) - (hits P s + hits P t)| ≤ 1 := by
  have he (u : Finset ℕ) :
      hits P u + hits (fun d => ¬P d) u = ((starts u).card:ℝ) := by
    unfold hits
    rw [← Nat.cast_add]
    congr 1
    convert card_filter_add_card_filter_not (s := starts u) (fun i => P (gap u i)) using 3
    congr
  have hu : ((starts (s ∪ t)).card:ℝ) ≤ (starts s).card + ((starts t).card:ℝ) + 1 := by
    have h' : (starts (s ∪ t)).card ≤ (starts s).card + (starts t).card + 1 := by
      simp only [card_starts]
      have := card_union_le s t
      omega
    exact_mod_cast h'
  rw [abs_of_nonneg (sub_nonneg.mpr (hits_add_le P h))]
  linarith only [he s,he t,he (s ∪ t),hu,hits_add_le (fun d => ¬P d) h]

end NumberTheory.Distribution.DyadicGaps
