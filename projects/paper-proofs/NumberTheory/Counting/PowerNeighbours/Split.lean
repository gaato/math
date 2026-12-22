module

public import NumberTheory.Counting.PowerNeighbours.Moduli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reducible neighbours of squares and cubes
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {L K x y q a b : ℕ}

def smallThrough (L K : ℕ) := (Icc 1 (L^4)).filter fun n => radical n ≤ 2*K

theorem smallThrough_bound (L K : ℕ) : ((smallThrough L K).card:ℝ) ≤ 2*K*mass L := by
  rw [mass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show smallThrough L K ⊆ Icc 1 (L^4) from filter_subset ..)
    (f := fun m => 2*(K:ℝ)*(↑(radical m : ℕ):ℝ)⁻¹) (fun _ _ _ => by positivity))
  rw [show ((smallThrough L K).card:ℝ) = ∑ _ ∈ smallThrough L K, (1:ℝ) by simp]
  apply sum_le_sum
  intro n hn
  have := Nat.radical_pos n
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (mem_filter.mp hn).2

def small (K : ℕ) := smallThrough K K

theorem small_bound (K : ℕ) : ((small K).card:ℝ) ≤ 2*K*mass K :=
  smallThrough_bound K K

/-- A common prime can count twice in the product of the radicals.
The gcd absorbs this overlap. -/
theorem small_factor (hx : 0 < x) (hu : x ≤ L^4) (ha : a*b = x)
    (hr : a.gcd b * radical x ≤ (2*K)^2) : a ∈ smallThrough L K ∨ b ∈ smallThrough L K := by
  have hd : a ∣ x := ⟨_,ha.symm⟩
  have hd' : b ∣ x := ⟨_,ha.symm.trans (mul_comm ..)⟩
  have hl := (Radicals.product_le_gcd_mul hx hd hd').trans hr
  by_cases h : radical a ≤ 2*K
  · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hx,
      (Nat.le_of_dvd hx hd).trans hu⟩,h⟩)
  right
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd' hx,
    (Nat.le_of_dvd hx hd').trans hu⟩,?_⟩
  by_contra! h'
  exact hl.not_gt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) h')

/-- If a factorization has gcd at most three, a radical at most K²
forces at least one factor to have radical at most 2K. -/
private theorem one_small (hx : 0 < x) (hu : x ≤ K^4) (hr : radical x < K^2)
    (ha : a*b = x) (hg : a.gcd b ≤ 3) : a ∈ small K ∨ b ∈ small K := by
  apply small_factor hx hu ha
  exact (Nat.mul_le_mul hg hr.le).trans (by nlinarith)

def inputs (K : ℕ) (f : ℕ → ℕ) := (Icc 2 (K^2)).filter fun q => f q ∈ small K

def splitBases (K : ℕ) := inputs K (·-1) ∪ inputs K (·+1) ∪
  inputs K (fun q => q^2+q+1) ∪ inputs K (fun q => q^2+1-q)

theorem split_bound (K : ℕ) : (splitBases K).card ≤ 4*(small K).card := by
  have hi (f : ℕ → ℕ) (h : ∀ a b : ℕ, 1 < a → a < b → f a < f b) :
      (inputs K f).card ≤ (small K).card := by
    apply card_le_card_of_injOn f (fun _ ha => (mem_filter.mp ha).2)
    intro a ha b hb he
    exact le_antisymm (not_lt.mp fun h' =>
      (h b a (mem_Icc.mp (mem_filter.mp hb).1).1 h').ne he.symm)
      (not_lt.mp fun h' => (h a b (mem_Icc.mp (mem_filter.mp ha).1).1 h').ne he)
  have h₁ := hi (·-1) (by intros; omega)
  have h₂ := hi (·+1) (by intros; omega)
  have h₃ := hi (fun q => q^2+q+1) (by intro a b ha hb; nlinarith)
  have h₄ := hi (fun q => q^2+1-q) (by
    intro a b ha hb
    have : a^2 + b < b^2 + a := by nlinarith
    have : a ≤ a^2 := by nlinarith
    omega)
  unfold splitBases
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) h₄).trans
  apply (Nat.add_le_add (Nat.add_le_add (card_union_le ..) h₃) le_rfl).trans
  omega

theorem split_mem (hq : 1 < q) (hk : q ≤ K^2) (hx : 0 < x) (hu : x ≤ K^4)
    (hr : radical x < q) (he : x+1 = q^2 ∨ x+1 = q^3 ∨ q^3+1 = x) :
    q ∈ splitBases K := by
  have hh {a b : ℕ} := one_small (a := a) (b := b) hx hu (hr.trans_le hk)
  have hm : q ∈ Icc 2 (K^2) := mem_Icc.mpr ⟨hq,hk⟩
  simp only [splitBases,inputs,mem_union,mem_filter,hm,true_and]
  have heq : q-1+1 = q := by omega
  rcases he with he|he|he
  · left; left
    apply hh
    · nlinarith only [he,congrArg (· * (q+1)) heq]
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (q-1) (q+1)) (Nat.gcd_dvd_left ..)
    rw [show q+1-(q-1) = 2 by omega] at h
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · left
    refine (hh (a := q-1) (b := q^2+q+1) ?_ ?_).imp_left Or.inl
    · nlinarith only [he,congrArg (· * (q^2+q+1)) heq]
    have he' : q^2+q+1 = (q-1)*(q+2)+3 := by nlinarith only [congrArg (· * (q+2)) heq]
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (q-1) (q^2+q+1))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) (q+2))
    rw [he',Nat.add_sub_cancel_left,← he'] at h
    exact Nat.le_of_dvd (by decide) h
  have hv : q^2+1-q+q = q^2+1 := Nat.sub_add_cancel (by nlinarith)
  refine (hh (a := q+1) (b := q^2+1-q) ?_ ?_).imp_left (fun h => Or.inl (Or.inr h))
  · nlinarith only [he,congrArg ((q+1) * ·) hv]
  have he' : q^2+1-q = (q+1)*(q-2)+3 := by
    nlinarith only [hv,congrArg ((q+1) * ·) (show q-2+2 = q by omega)]
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (q+1) (q^2+1-q))
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) (q-2))
  rw [he',Nat.add_sub_cancel_left,← he'] at h
  exact Nat.le_of_dvd (by decide) h

end NumberTheory.Counting.PowerNeighbours
