module

public import NumberTheory.Counting.RadicalValues.Angular
public import NumberTheory.Counting.RadicalValues.Roots
public import NumberTheory.Counting.RadicalValues.Exact
public import NumberTheory.Counting.RadicalValues.Quadrants
import Mathlib.Tactic.Ring

/-! # A linear bound in the power and the divisor count -/

@[expose] public section
namespace NumberTheory.Counting.RadicalValues
open Finset PowerNeighbours Zsqrtd
open scoped Classical

/-- The residue and half-open quadrant determine the coefficient.
The angular record and dyadic interval then determine the input. -/
theorem power_count_linear {e T k : ℕ} (he₂ : 2 ≤ e) (hk : 0 < k) :
    (powers squarePlusOne T k e).card ≤
      16 * e * k.divisors.card * (Nat.log 2 T+1) := by
  let S := powers squarePlusOne T k e
  have factors (n : ℕ) (hn : n ∈ S) : ∃ w z : GaussianInt,
      point n = w*z^e ∧ w.norm = (k:ℤ) := by
    obtain ⟨_,t,h⟩ := mem_filter.mp hn
    exact power_encoding_exact he₂ h
  choose! w z he hn using factors
  have hp (n : ℕ) (h : n ∈ S) : 0 < (w n).norm := by
    rw [hn n h]
    exact_mod_cast hk
  let R := classes squarePlusOne k
  let Q := (univ : Finset (Bool × Bool))
  let key (n : ℕ) := (n%k,quadrant (w n),arc e (z n),Nat.log 2 n)
  have hi : S.card ≤ (R ×ˢ Q ×ˢ range (4*e) ×ˢ range (Nat.log 2 T+1)).card := by
    apply card_le_card_of_injOn key
    · intro n h
      obtain ⟨hw,t,ht⟩ := mem_filter.mp h
      have hr : n%k ∈ R :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),n,rfl,t^e,ht⟩
      exact mem_product.mpr ⟨hr,mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨mem_range.mpr (arc_lt he₂ _),mem_range.mpr
        (Nat.lt_succ_of_le (show Nat.log 2 n ≤ Nat.log 2 T from Nat.log_mono_right (mem_Icc.mp hw).2))⟩⟩⟩
    intro a ha b hb hh
    simp only [key,Prod.mk.injEq] at hh
    obtain ⟨hr,hw,hz,hl⟩ := hh
    have eq : w a = w b := by
      apply same_divisor_of_pos (a := a) (b := b) ⟨_,he a ha⟩ ⟨_,he b hb⟩
        ((hn a ha).trans (hn b hb).symm) (hp a ha) (quadrant_pos (hp a ha) (hp b hb) hw)
      rw [hn a ha]
      exact Nat.modEq_iff_dvd.mp hr
    have h := he b hb
    rw [← eq] at h
    exact same_arc_input he₂ (hp a ha) hz (he a ha) h
      (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1 hl
  apply hi.trans
  have hq : Q.card = 4 := by simp [Q]
  simp only [card_product,hq,card_range]
  apply (Nat.mul_le_mul_right _ (classes_sharp hk)).trans
  exact le_of_eq (by ring)

end NumberTheory.Counting.RadicalValues
