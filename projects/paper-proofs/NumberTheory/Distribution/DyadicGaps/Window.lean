module

public import NumberTheory.Distribution.GridCutoff
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Successive links in a finite window

We sample the left endpoint in the first unit cell. The right endpoint
may lie in a later cell, so the count must use the whole window.
-/

@[expose] public section
namespace NumberTheory.Distribution.DyadicGaps.Window

open Finset Filter Topology GridCutoff

variable {A B : Finset ℚ} {d x : ℚ}

/-- Left endpoints in (0,1] whose immediate successor in A is x+d. -/
def links (d : ℚ) (A : Finset ℚ) : Finset ℚ :=
  A.filter fun x => 0 < x ∧ x ≤ 1 ∧ x < x+d ∧ x+d ∈ A ∧
    ∀ y ∈ A, x < y → x+d ≤ y

theorem mem_links :
    x ∈ links d A ↔ x ∈ A ∧ 0 < x ∧ x ≤ 1 ∧ x < x+d ∧ x+d ∈ A ∧
      ∀ y ∈ A, x < y → x+d ≤ y := mem_filter

/-- Any lost link has at least one endpoint among the deleted points. -/
theorem lost (h : B ⊆ A) (d : ℚ) :
    (links d A \ links d B).card ≤ 2 * (A \ B).card := by
  have hs : links d A \ links d B ⊆ (A \ B) ∪ (A \ B).image (· - d) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨ha,h₀,h₁,hd,he,hg⟩ := mem_links.mp ha
    by_cases hu : x ∈ B
    · have hv : x+d ∉ B := fun hv => hb (mem_links.mpr
        ⟨hu,h₀,h₁,hd,hv,fun _ hy => hg _ (h hy)⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨he,hv⟩,add_sub_cancel_right ..⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hu⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- A newly formed link contains a deleted point in its interior.
Distinct new links have disjoint interiors. -/
theorem gained (h : B ⊆ A) (d : ℚ) :
    (links d B \ links d A).card ≤ (A \ B).card := by
  have witness (x) (hx : x ∈ links d B \ links d A) :
      ∃ y ∈ A \ B, x < y ∧ y < x+d := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hx
    obtain ⟨hb,h₀,h₁,hd,he,hg⟩ := mem_links.mp hb
    by_contra hn
    apply ha
    refine mem_links.mpr ⟨h hb,h₀,h₁,hd,h he,fun y hy hlt => ?_⟩
    by_contra! hy'
    exact hn ⟨y,mem_sdiff.mpr ⟨hy,fun hb' => hy'.not_ge (hg y hb' hlt)⟩,hlt,hy'⟩
  choose! f hf using witness
  refine card_le_card_of_injOn f (fun x hx => (hf x hx).1) ?_
  have order (x y) (hx : x ∈ links d B \ links d A) (hy : y ∈ links d B \ links d A)
      (hlt : x < y) : f x < f y := by
    have hi := (mem_links.mp (mem_sdiff.mp hx).1).2.2.2.2.2
    have hy' := (mem_links.mp (mem_sdiff.mp hy).1).1
    exact (hf x hx).2.2.trans_le ((hi y hy' hlt).trans (hf y hy).2.1.le)
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h' => (order y x hy hx h').ne he.symm)
    (le_of_not_gt fun h' => (order x y hx hy h').ne he)

theorem count_error (h : B ⊆ A) (d : ℚ) :
    |((links d A).card : ℝ) - (links d B).card| ≤ 2 * ((A \ B).card : ℝ) := by
  have ha := card_le_card_sdiff_add_card (s := links d A) (t := links d B)
  have hb := card_le_card_sdiff_add_card (s := links d B) (t := links d A)
  have hl := lost h d
  have hg := gained h d
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by omega : _)

/-- Convergence of the mean number of links of length d. -/
theorem expected_links {G : ℕ → Finset ℚ} {p : Law ℚ} {q : ℕ → Law ℚ}
    (h : Approximation G p q) (d : ℚ) :
    Tendsto (fun n => ∑' A, (q n).mass A * (links d A).card) atTop
      (𝓝 (∑' A, p.mass A * (links d A).card)) := by
  apply h.expectation (f := fun A => (links d A).card)
  intro A
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

end NumberTheory.Distribution.DyadicGaps.Window
