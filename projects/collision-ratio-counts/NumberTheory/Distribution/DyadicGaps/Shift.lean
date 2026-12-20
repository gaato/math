module

public import NumberTheory.Distribution.DyadicGaps.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive gaps in overlapping samples

For a fixed subset of the integers the windows (X,2X] and (X+1,2X+2]
share every old consecutive gap except possibly the one starting at
X+1. Changing the window affects bounded tests by a bounded total.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Real Filter Topology Finset

def Sliding (s : ℕ → Finset ℕ) : Prop :=
  ∃ P : ℕ → Prop, ∀ X i, i ∈ s X ↔ (X < i ∧ i ≤ 2*X) ∧ P i

variable {s : ℕ → Finset ℕ} {t : Finset ℕ} {f : ℝ → ℝ} {X i : ℕ}

private theorem Sliding.retain (hs : Sliding s)
    (hi : i ∈ (starts (s X)).erase (X+1)) :
    i ∈ starts (s (X+1)) ∧ gap (s (X+1)) i = gap (s X) i := by
  obtain ⟨P,hP⟩ := hs
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  obtain ⟨hj,hij,hmin⟩ := following_spec hi
  obtain ⟨hi',hp⟩ := (hP X i).mp (mem_filter.mp hi).1
  obtain ⟨hj',hq⟩ := (hP X _).mp hj
  have ha := (hP (X+1) i).mpr ⟨by omega,hp⟩
  have hb := (hP (X+1) _).mpr ⟨by omega,hq⟩
  have hc : i ∈ starts (s (X+1)) := mem_filter.mpr ⟨ha,_,mem_filter.mpr ⟨hb,hij⟩⟩
  refine ⟨hc,?_⟩
  obtain ⟨hk,hik,hmin'⟩ := following_spec hc
  have hkj := hmin' _ hb hij
  obtain ⟨hk',hr⟩ := (hP (X+1) _).mp hk
  have hjk := hmin _ ((hP X _).mpr ⟨by omega,hr⟩) hik
  exact congrArg (· - i) (Nat.le_antisymm hkj hjk)

theorem Sliding.next_card (hs : Sliding s) (X : ℕ) :
    (starts (s (X+1))).card ≤ (starts (s X)).card + 3 := by
  obtain ⟨P,hP⟩ := hs
  have h : s (X+1) ⊆ insert (2*X+1) (insert (2*X+2) (s X)) := by
    intro i hi
    obtain ⟨hi,hq⟩ := (hP (X+1) i).mp hi
    simp only [mem_insert,hP,hq,and_true]
    omega
  have h₁ : (starts (s (X+1))).card ≤ (insert (2*X+1) (insert (2*X+2) (s X))).card :=
    (card_le_card (filter_subset _ _)).trans (card_le_card h)
  have h₂ := card_insert_le (2*X+1) (insert (2*X+2) (s X))
  have h₃ := card_insert_le (2*X+2) (s X)
  have h₄ := card_starts (s X)
  omega

private def score (t : Finset ℕ) (v : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ starts t, f (gap t i / v)

private theorem score_bounds (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (t : Finset ℕ) (v : ℝ) :
    0 ≤ average t v f ∧ average t v f ≤ 1 ∧
      score t v f = (starts t).card * average t v f := by
  by_cases hn : (starts t).card = 0
  · simp [average,score,card_eq_zero.mp hn]
  have hp : (0:ℝ) < (starts t).card := by positivity
  rw [average,score,div_le_iff₀ hp,one_mul,mul_div_cancel₀ _ hp.ne']
  refine ⟨div_nonneg (sum_nonneg (fun _ _ => (hf _).1)) hp.le,?_,rfl⟩
  simpa using sum_le_card_nsmul (starts t) (fun i => f (gap t i / v)) 1 (fun _ _ => (hf _).2)

theorem Sliding.compare (hs : Sliding s) (X : ℕ) (v : ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ starts (s X), f (gap (s X) i / v)) ≤
      (starts (s X)).card * average (s (X+1)) v f + 4 := by
  have hp : (∑ i ∈ (starts (s X)).erase (X+1), f (gap (s X) i / v)) ≤
      score (s (X+1)) v f := by
    rw [sum_congr rfl fun _ hi => congrArg (fun g : ℕ => f (g/v)) (hs.retain hi).2.symm]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (hs.retain h).1) (fun _ _ _ => (hf _).1)
  have hu : score (s X) v f ≤ score (s (X+1)) v f + 1 := by
    unfold score
    by_cases h : X+1 ∈ starts (s X)
    · rw [← sum_erase_add _ _ h]
      exact add_le_add hp (hf _).2
    rw [erase_eq_of_notMem h] at hp
    exact hp.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hl,hr,he⟩ := score_bounds hf (s (X+1)) v
  rw [he] at hu
  have hj : ((starts (s (X+1))).card:ℝ) ≤ (starts (s X)).card + 3 :=
    by exact_mod_cast hs.next_card X
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right hj hl,hr])

theorem score_eq (t : Finset ℕ) (v : ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ starts t, f (gap t i / v)) = (starts t).card * average t v f :=
  (score_bounds hf t v).2.2

end NumberTheory.Distribution.DyadicGaps
