module

public import NumberTheory.Counting.RadicalValues.SectorPowers
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-size angular records for Gaussian power fibres

For a common arc of width π/(2e), every power through e of z·conj(v)
has nonnegative real part. Applying this also to the doubled index gives
the cone condition needed for the integral spacing argument.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open PowerNeighbours Zsqrtd
open scoped Real ComplexConjugate
variable {z v w : GaussianInt} {a b e : ℕ}

def angularPosition (e : ℕ) (z : GaussianInt) :=
  (π - (z : ℂ).arg) * (2 * e) / π

/-- Index the half-open arcs clockwise from π, using arg ∈ (-π, π]. -/
def arc (e : ℕ) (z : GaussianInt) := ⌊angularPosition e z⌋₊

private theorem angularPosition_nonneg (e : ℕ) (z : GaussianInt) : 0 ≤ angularPosition e z := by
  have := sub_nonneg.mpr (Complex.arg_le_pi (z : ℂ))
  unfold angularPosition
  positivity

theorem arc_lt (he : 2 ≤ e) (z : GaussianInt) : arc e z < 4*e := by
  apply (Nat.floor_lt (angularPosition_nonneg e z)).mpr
  unfold angularPosition
  rw [div_lt_iff₀ Real.pi_pos]
  push_cast
  have hp : (0:ℝ) < e := by positivity
  nlinarith only [mul_lt_mul_of_pos_right (Complex.neg_pi_lt_arg (z : ℂ)) hp]

private theorem delta_lt (hs : arc e z = arc e v) :
    ((z : ℂ).arg - (v : ℂ).arg) * e < π / 2 := by
  have hz : (arc e z : ℝ) ≤ angularPosition e z := Nat.floor_le (angularPosition_nonneg _ _)
  have hv : angularPosition e v < (arc e v : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hs] at hz
  have h : angularPosition e v - angularPosition e z < 1 := by linarith only [hz,hv]
  unfold angularPosition at h
  rw [← sub_div,div_lt_iff₀ Real.pi_pos] at h
  linarith only [h]

private theorem polar (x y : ℂ) (i : ℕ) :
    ((x * conj y)^i).re =
      (‖x‖ * ‖y‖)^i * Real.cos (i * (x.arg - y.arg)) := by
  have h : x * conj y = ↑(‖x‖ * ‖y‖) * Complex.exp (↑(x.arg - y.arg) * Complex.I) := by
    calc
      _ = (↑‖x‖ * Complex.exp (x.arg * Complex.I)) *
          conj (↑‖y‖ * Complex.exp (y.arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I,Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
          Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,
          Complex.exp_add,mul_neg]
        ring
  rw [h,mul_pow,← Complex.exp_natCast_mul,← mul_assoc,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem argument_prefix_real
    (hd : |((z : ℂ).arg - (v : ℂ).arg) * e| < π / 2) (i : ℕ) (hi : i ≤ e) :
    0 ≤ ((z * star v)^i).re := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e)] at hd
  have hh : |(i : ℝ) * ((z : ℂ).arg - (v : ℂ).arg)| ≤ π / 2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (abs_nonneg _)).trans hd.le
  apply (Int.cast_nonneg_iff (R := ℝ)).mp
  rw [GaussianInt.intCast_re]
  change 0 ≤ (GaussianInt.toComplex ((z * star v)^i)).re
  rw [map_pow,map_mul]
  rw [GaussianInt.toComplex_star,polar]
  exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc (abs_le.mp hh))

theorem arc_prefix_real (hs : arc e z = arc e v) (i : ℕ) (hi : i ≤ e) :
    0 ≤ ((z * star v)^i).re := by
  have hd := abs_lt.mpr (show -(π / 2) < ((z : ℂ).arg - (v : ℂ).arg) * e ∧
      ((z : ℂ).arg - (v : ℂ).arg) * e < π / 2 from
    ⟨by linarith only [delta_lt hs.symm],delta_lt hs⟩)
  exact argument_prefix_real hd i hi

theorem same_arc_input (he : 2 ≤ e) (hw : 0 < w.norm)
    (hs : arc e z = arc e v) (ha : point a = w*z^e)
    (hb : point b = w*v^e) (hp : 0 < a) (hq : 0 < b)
    (hl : Nat.log 2 a = Nat.log 2 b) : a = b := by
  refine same_cone_input he hw ?_ ha hb hp hq hl
  intro i hi
  have hr := arc_prefix_real hs i (by omega)
  have hd := arc_prefix_real hs (i+i) (by omega)
  rw [pow_add,re_mul] at hd
  apply (sq_le_sq.mp ?_).trans (abs_of_nonneg hr).le
  nlinarith only [hd]

end NumberTheory.Counting.RadicalValues
