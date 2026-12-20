module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacing in the two Pell equations
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

variable {s : Bool} {q t k l r X : ℕ}

/-- If s holds the power q^j is the smaller term. -/
def top (s : Bool) (n : ℕ) : ℕ := if s then n+1 else n

/-- For the two signs of the Pell equation, group solutions by the
dyadic interval of the square factor. No fundamental unit is needed. -/
private theorem separated (hk : 0 < k) (hl : k < l) (hq : k ≤ q) (ht : l ≤ t)
    (h : top s (q^2) = top (!s) (r*k^2))
    (h' : top s (t^2) = top (!s) (r*l^2)) : 2*k < l := by
  have hk' := Nat.mul_le_mul_right l hq
  have hl' := Nat.mul_le_mul_right k ht
  have he : (q*l)^2 + l^2 = (t*k)^2 + k^2 ∨ (q*l)^2 + k^2 = (t*k)^2 + l^2 := by
    cases s <;> simp only [top,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false] at h h'
    · right
      nlinarith only [congrArg (· * l^2) h,congrArg (· * k^2) h']
    · left
      nlinarith only [congrArg (· * l^2) h,congrArg (· * k^2) h']
  have hz : k^2 < l^2 := by nlinarith
  have hi : 2*(k*l) < l^2 := by
    rcases he with he|he
    · have ha : q*l < t*k := by
        by_contra! hn
        nlinarith only [hn,he,hz,Nat.pow_le_pow_left hn 2]
      have hb := Nat.pow_le_pow_left (show q*l+1 ≤ t*k from ha) 2
      nlinarith only [he,hb,hk']
    have ha : t*k < q*l := by
      by_contra! hn
      nlinarith only [hn,he,hz,Nat.pow_le_pow_left hn 2]
    have hb := Nat.pow_le_pow_left (show t*k+1 ≤ q*l from ha) 2
    nlinarith only [he,hb,hl']
  nlinarith

def factors (s : Bool) (X r : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun k => ∃ q, k ≤ q ∧ top s (q^2) = top (!s) (r*k^2)

theorem factors_bound (s : Bool) (X r : ℕ) :
    (factors s X r).card ≤ Nat.log 2 X + 1 := by
  have hi {k l} (hk : k ∈ factors s X r) (hl : l ∈ factors s X r) (h : k < l) :
      Nat.log 2 k < Nat.log 2 l := by
    obtain ⟨hk,q,hq,he⟩ := mem_filter.mp hk
    obtain ⟨_,t,ht,he'⟩ := mem_filter.mp hl
    have hk' : 0 < k := (mem_Icc.mp hk).1
    have hh := separated hk' h hq ht he he'
    refine Nat.le_log_of_pow_le (by decide) ?_
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hk'.ne')).trans hh.le
  rw [← card_range (Nat.log 2 X + 1)]
  apply card_le_card_of_injOn (Nat.log 2)
  · exact fun k hk => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right ((mem_Icc.mp (mem_filter.mp hk).1).2)))
  intro k hk l hl he
  exact le_antisymm (not_lt.mp fun h => (hi hl hk h).ne he.symm)
    (not_lt.mp fun h => (hi hk hl h).ne he)

end NumberTheory.Counting.PowerNeighbours
