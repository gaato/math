module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive height and finite balls in the rationals
-/

@[expose] public section
namespace NumberTheory.RationalHeight

open Finset

/-- Naive multiplicative height, using the reduced fraction. -/
def height (x : ℚ) := max x.num.natAbs x.den

def ball (N : ℕ) : Finset ℚ :=
  ((((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ Ioc 0 N).image fun z => (z.1:ℚ)/z.2).filter fun x => height x ≤ N)

variable {x t : ℚ} {N p : ℕ}

@[simp] theorem height_neg (x : ℚ) : height (-x) = height x := by simp [height]

theorem height_iff : height x ≤ N ↔ x.num.natAbs ≤ N ∧ x.den ≤ N := max_le_iff

@[simp] theorem mem_ball : x ∈ ball N ↔ height x ≤ N := by
  rw [ball,mem_filter,and_iff_right_iff_imp]
  intro h
  obtain ⟨hl,hr⟩ := height_iff.mp h
  refine mem_image.mpr ⟨(x.num,x.den),mem_product.mpr
    ⟨mem_Icc.mpr ?_,mem_Ioc.mpr ⟨x.den_pos,hr⟩⟩,x.num_div_den⟩
  dsimp
  omega

theorem height_finite (N : ℕ) : Set.Finite {x : ℚ | height x ≤ N} := by
  exact (ball N).finite_toSet.subset fun _ h => mem_ball.mpr h

theorem reduced_den {n d : ℕ} (hd : 0 < d) (hc : n.Coprime d) :
    ((n:ℚ)/d).den = d := by
  have hh := Rat.den_div_eq_of_coprime (a := n) (b := d) (by positivity)
    (by simpa using hc)
  push_cast at hh
  exact Int.ofNat_inj.mp hh

theorem height_mul (t : ℚ) (p : ℕ) :
    height (t*p) ≤ max (t.num.natAbs*p) t.den := by
  rw [height,Rat.num_mul,Rat.den_mul,Rat.num_natCast,Rat.den_natCast,mul_one]
  exact max_le_max ((Int.natAbs_ediv_le_natAbs ..).trans
    (by rw [Int.natAbs_mul,Int.natAbs_natCast])) (Nat.div_le_self ..)

theorem same_den (h : x = t*p) (hd : x.den = t.den) :
    x.num.natAbs = t.num.natAbs*p := by
  have he : x.num = t.num*p := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← x.mul_den_eq_num,← t.mul_den_eq_num,hd,h]
    ring
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]

end NumberTheory.RationalHeight
