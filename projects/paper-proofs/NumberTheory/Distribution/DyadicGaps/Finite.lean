module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of consecutive gaps on a finite grid

If most points of a finite set are multiples of q, then most short
consecutive gaps are among the first few multiples of q. All estimates
here are deterministic. The modulus need not be a power of two.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset
open Classical

variable {s : Finset ℕ} {i j q M X : ℕ}

def starts (s : Finset ℕ) :=
  s.filter fun i => (s.filter (i < ·)).Nonempty

/-- The value at points without a successor is never sampled. -/
def following (s : Finset ℕ) (i : ℕ) :=
  if h : (s.filter (i < ·)).Nonempty then (s.filter (i < ·)).min' h else i

def gap (s : Finset ℕ) (i : ℕ) := following s i - i

/-- The empirical average over exactly the consecutive gaps. -/
def average (s : Finset ℕ) (scale : ℝ) (f : ℝ → ℝ) :=
  (∑ i ∈ starts s, f (gap s i / scale)) / (starts s).card

def offGrid (s : Finset ℕ) (q : ℕ) := s.filter fun i => ¬q ∣ i

def onProgression (s : Finset ℕ) (q M i : ℕ) : Prop :=
  ∃ d ∈ Icc 1 M, gap s i = q*d

def regular (s : Finset ℕ) (q M : ℕ) :=
  (starts s).filter (onProgression s q M)

theorem starts_eq_erase {t : Finset ℕ} (h : t.Nonempty) : starts t = t.erase (t.max' h) := by
  ext i
  rw [starts,mem_filter,mem_erase]
  constructor
  · rintro ⟨hi,j,hj⟩
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    exact ⟨(hij.trans_le (le_max' _ _ hj)).ne,hi⟩
  rintro ⟨hne,hi⟩
  exact ⟨hi,_,mem_filter.mpr ⟨max'_mem _ _,lt_of_le_of_ne (le_max' _ _ hi) hne⟩⟩

theorem card_starts (t : Finset ℕ) : (starts t).card = t.card - 1 := by
  rcases t.eq_empty_or_nonempty with h|h
  · simp [h,starts]
  exact (congrArg Finset.card (starts_eq_erase h)).trans (card_erase_of_mem (max'_mem _ _))

theorem following_spec (hi : i ∈ starts s) :
    following s i ∈ s ∧ i < following s i ∧ ∀ j ∈ s, i < j → following s i ≤ j := by
  have hh := (mem_filter.mp hi).2
  rw [following,dite_eq_left hh]
  obtain ⟨ha,hb⟩ := mem_filter.mp (min'_mem _ hh)
  exact ⟨ha,hb,fun _ hj h => min'_le _ _ (mem_filter.mpr ⟨hj,h⟩)⟩

theorem following_injective : Set.InjOn (following s) ↑(starts s) := by
  intro i hi j hj h
  obtain ⟨_,hi',hi''⟩ := following_spec hi
  obtain ⟨_,hj',hj''⟩ := following_spec hj
  rcases lt_trichotomy i j with h'|h'|h'
  · have := hi'' j (mem_filter.mp hj).1 h'
    omega
  · exact h'
  have := hj'' i (mem_filter.mp hi).1 h'
  omega

/-- Points without a second member in the next h positions. -/
def far (s : Finset ℕ) (h : ℕ) :=
  s.filter fun i => ∀ j ∈ s, i < j → i+h < j

theorem far_bound (hs : ∀ i ∈ s, i ≤ 2*X) {h : ℕ} (hh : 0 < h) :
    (far s h).card ≤ 2*X/h+1 := by
  rw [← card_range (2*X/h+1)]
  apply card_le_card_of_injOn (fun i => i/h)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs i (mem_filter.mp hi).1)))
  intro i hi j hj he
  change i/h = j/h at he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have hu := Nat.lt_div_mul_add (a := i) hh
  have hv := Nat.lt_div_mul_add (a := j) hh
  have hw := Nat.div_mul_le_self i h
  have hx := Nat.div_mul_le_self j h
  rw [he] at hu hw
  rcases lt_trichotomy i j with h'|h'|h'
  · have := hi' j hj h'
    omega
  · exact h'
  have := hj' i hi h'
  omega

theorem exceptional (hs : ∀ i ∈ s, i ≤ 2*X) (hq : 0 < q) (hm : 0 < M) :
    s.card ≤ (regular s q M).card + 2*(offGrid s q).card + (2*X/(q*M)+1) := by
  let T := (starts s).filter fun i => ¬q ∣ following s i
  have ht : T.card ≤ (offGrid s q).card := by
    apply card_le_card_of_injOn (following s)
    · intro i hi
      obtain ⟨h,k⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(following_spec h).1,k⟩
    exact following_injective.mono (filter_subset ..)
  have hi : s ⊆ regular s q M ∪ offGrid s q ∪ T ∪ far s (q*M) := by
    intro i hi
    simp only [mem_union]
    by_cases h : ∀ j ∈ s, i < j → i+q*M < j
    · exact Or.inr (mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨j,hj,hl,hu⟩ := h
    have hk : i ∈ starts s := mem_filter.mpr ⟨hi,⟨j,mem_filter.mpr ⟨hj,hl⟩⟩⟩
    by_cases hn : q ∣ i
    · by_cases hd : q ∣ following s i
      · obtain ⟨_,hv,hw⟩ := following_spec hk
        obtain ⟨d,he⟩ := Nat.dvd_sub hd hn
        have := hw j hj hl
        have hd₁ : 1 ≤ d := Nat.pos_of_mul_pos_left (show 0 < q*d by omega)
        have hd₂ := Nat.le_of_mul_le_mul_left (by omega : q*d ≤ q*M) hq
        exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hk,d,mem_Icc.mpr ⟨hd₁,hd₂⟩,he⟩)))
      exact Or.inl (Or.inr (mem_filter.mpr ⟨hk,hd⟩))
    exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hi,hn⟩)))
  have h₁ := card_union_le (regular s q M) (offGrid s q)
  have h₂ := card_union_le (regular s q M ∪ offGrid s q) T
  have h₃ := (card_le_card hi).trans (card_union_le ..)
  have h₄ := far_bound hs (Nat.mul_pos hq hm)
  omega

/-- A test above 3/4 on a grid capturing at least 3/4 of the sample
has empirical average at least 9/16. -/
theorem on_grid {v : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s.card) (hr : 3*s.card ≤ 4*(regular s q M).card)
    (hf : ∀ x, 0 ≤ f x) (hu : ∀ d ∈ Icc 1 M, 3/4 ≤ f ((q:ℝ) / v * d)) :
    9/16 ≤ average s v f := by
  have h₁ : (regular s q M).card ≤ (starts s).card := card_le_card (filter_subset ..)
  have h₂ : (starts s).card ≤ s.card := card_le_card (filter_subset ..)
  have h₃ : (0:ℝ) < (starts s).card := by exact_mod_cast (show 0 < (starts s).card by omega)
  have h₄ : (∑ _i ∈ regular s q M, (3:ℝ)/4) ≤ ∑ i ∈ starts s, f (gap s i / v) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show regular s q M ⊆ starts s from filter_subset ..)
      (fun i _ _ => hf (gap s i / v)))
    apply sum_le_sum
    intro i hi
    obtain ⟨_,d,hd,he⟩ := mem_filter.mp hi
    rw [he,Nat.cast_mul,mul_div_right_comm]
    exact hu d hd
  rw [sum_const,nsmul_eq_mul] at h₄
  rw [average,le_div_iff₀ h₃]
  linarith only [h₄,Nat.cast_le (α := ℝ) |>.mpr h₂,
    show 3*(s.card:ℝ) ≤ 4*((regular s q M).card:ℝ) by exact_mod_cast hr]

end NumberTheory.Distribution.DyadicGaps
