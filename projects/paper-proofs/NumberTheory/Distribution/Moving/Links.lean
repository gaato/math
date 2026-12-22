module

public import NumberTheory.Distribution.DyadicGaps.Deletion
public import NumberTheory.Distribution.DyadicGaps.Tight
public import NumberTheory.Distribution.Moving.Tests
import NumberTheory.Distribution.Density
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Consecutive gaps on a subgrid as finite patterns
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Finset DyadicGaps

variable {s : Finset ℕ} {q l N u : ℕ}

/-- A success followed by exactly l-1 failures and one success. -/
def word (F : ℕ → Prop) (l u : ℕ) : Prop :=
  F u ∧ F (u+l) ∧ ∀ j ∈ Ico 1 l, ¬F (u+j)

theorem multiplier_word {a : ℕ → ℝ} {F : ℕ → ℕ → Prop}
    (h : ∀ j, Multiplier a (fun n u => F n (u+j))) (l : ℕ) :
    Multiplier a (fun n u => word (F n) l u) :=
  (h 0).and ((h l).and (Multiplier.all (Ico 1 l) (fun i _ => (h i).not)))

def grid (s : Finset ℕ) (q : ℕ) := s.filter fun i => q ∣ i

def links (s : Finset ℕ) (q l : ℕ) :=
  (starts (grid s q)).filter fun i => gap (grid s q) i = q*l

theorem mem_links (hq : 0 < q) (hl : 0 < l) :
    q*u ∈ links s q l ↔ word (fun v => q*v ∈ s) l u := by
  have hg (z : ℕ) : q*z ∈ grid s q ↔ q*z ∈ s := by
    rw [grid,mem_filter,and_iff_left (dvd_mul_right ..)]
  rw [links,mem_filter,next_iff (Nat.mul_pos hq hl),hg,← mul_add,hg]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h j hj hj'
    apply h (q*j)
    · obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      exact mem_Ico.mpr ⟨Nat.mul_pos hq h₁,Nat.mul_lt_mul_of_pos_left h₂ hq⟩
    rw [← mul_add,hg]
    exact hj'
  intro h z hz hz'
  obtain ⟨j,rfl⟩ := (Nat.dvd_add_right (dvd_mul_right q u)).mp (mem_filter.mp hz').2
  rw [← mul_add,hg] at hz'
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
  exact h j (mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left h₁,Nat.lt_of_mul_lt_mul_left h₂⟩) hz'

theorem link_count (hs : s ⊆ Ioc 0 N) (hq : 0 < q) (hl : 0 < l) :
    ((links s q l).card:ℝ) =
      ∑ u ∈ Ioc 0 (N / q), bit (word (fun v => q*v ∈ s) l u) := by
  have he : ((Ioc 0 N).filter fun i => q ∣ i).filter (· ∈ links s q l) = links s q l := by
    ext i
    refine mem_filter.trans (and_iff_right_of_imp ?_)
    intro hi
    have h : i ∈ grid s q := (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hh : ((links s q l).card:ℝ) =
      ∑ i ∈ Ioc 0 N with q ∣ i, bit (i ∈ links s q l) := by
    have hb (i : ℕ) : bit (i ∈ links s q l) =
        if i ∈ links s q l then 1 else 0 := by by_cases h : i ∈ links s q l <;> simp [h]
    simp_rw [hb]
    rw [sum_boole,he]
  rw [hh,sum_multiples hq,Nat.floor_div_natCast,Nat.floor_natCast]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_comm u,mem_links hq hl]

/-- Comparison with the original sample, keeping the original denominator. -/
theorem link_error (s : Finset ℕ) (k j l : ℕ) :
    |frequency s (k+j) ((l:ℚ)/2^j) -
      (links s (2^k) l).card / ((starts s).card:ℝ)| ≤
        2*((offGrid s (2^k)).card:ℝ)/(starts s).card := by
  have he (d : ℕ) : (d:ℚ)/2^(k+j) = (l:ℚ)/2^j ↔ d = 2^k*l := by
    rw [pow_add,div_eq_div_iff (by positivity) (by positivity),← mul_assoc,mul_comm (l:ℚ),
      mul_left_inj' (by positivity : (2:ℚ)^j ≠ 0)]
    norm_cast
  unfold frequency
  simp_rw [he]
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (starts s).card)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := deletion (show grid s (2^k) ⊆ s from filter_subset ..) (fun d => d = 2^k*l)
  rw [show s \ grid s (2^k) = offGrid s (2^k) by
    ext i; simp [grid,offGrid]; tauto] at h
  exact h

end NumberTheory.Distribution.Moving
