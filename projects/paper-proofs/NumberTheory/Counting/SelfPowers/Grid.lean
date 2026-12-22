module

public import NumberTheory.Counting.Rankin
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithm of a partition product with equally spaced costs

After multiplying by the mesh, the contribution of the j-th logarithmic
series term lies between zero and 1/j². It tends to 1/j² as the mesh
shrinks and the last grid point tends to infinity. The sum of these
bounds is the constant ζ(2).
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset Rankin

def zetaTwo : ℝ := ∑' k : ℕ, 1 / ((k:ℝ)+1)^2

private theorem inverse_squares : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
  simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem zetaTwo_pos : 0 < zetaTwo :=
  inverse_squares.tsum_pos (fun _ => by positivity) 0 (by norm_num)

variable {x : ℝ}

theorem loss_antitone (hx : 0 < x) {y : ℝ} (h : x ≤ y) : loss y ≤ loss x := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hf := sub_pos.mpr (one_lt_exp_iff.mpr (hx.trans_le h))
  exact log_le_log (by positivity)
    (add_le_add le_rfl (one_div_le_one_div_of_le he (sub_le_sub (exp_le_exp.mpr h) le_rfl)))

private theorem expand_loss (hx : 0 < x) :
    HasSum (fun k : ℕ => exp (-((k:ℝ)+1)*x) / ((k:ℝ)+1)) (loss x) := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h : |exp (-x)| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos hx
  have hr : loss x = -log (1-exp (-x)) := by
    rw [loss,← log_inv,exp_neg]
    congr 1
    field_simp
    ring
  rw [hr]
  refine (hasSum_pow_div_log_of_abs_lt_one h).congr_fun fun k => ?_
  rw [← exp_natCast_mul,Nat.cast_add,Nat.cast_one,neg_mul,mul_neg]

private theorem geometric (n : ℕ) (hx : 0 < x) :
    ∑ i ∈ range n, exp (-x*((i:ℝ)+1)) = (1-exp (-x*n))/(exp x-1) := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [eq_div_iff he.ne']
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih,Nat.cast_succ,mul_sub,mul_one,← exp_add]
    rw [show -x*((n:ℝ)+1)+x = -x*n by ring]
    ring

private def contribution (x : ℝ) (n k : ℕ) :=
  let j := (k:ℝ)+1
  (j*x/(exp (j*x)-1)) * (1-exp (-(j*x)*n)) * (1/j^2)

private theorem grid_sum (n : ℕ) (hx : 0 < x) :
    HasSum (contribution x n) (x * ∑ i ∈ range n, loss (x*((i:ℝ)+1))) := by
  have h := (hasSum_sum (s := range n) (fun i _ =>
    expand_loss (show 0 < x*((i:ℝ)+1) by positivity))).mul_left x
  refine h.congr_fun fun k => ?_
  have hk := show 0 < (k:ℝ)+1 by positivity
  simp only [← mul_assoc,neg_mul ((k:ℝ)+1) x,← sum_div]
  rw [geometric n (mul_pos hk hx)]
  unfold contribution
  dsimp
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hk hx))
  field_simp

private theorem ratio_bounds (hx : 0 < x) :
    1-x ≤ x/(exp x-1) ∧ x/(exp x-1) ≤ 1 := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [le_div_iff₀ he,div_le_iff₀ he]
  have hi := add_one_le_exp (-x)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hi
  constructor <;> linarith [add_one_le_exp x]

private theorem dominated (n k : ℕ) (hx : 0 < x) :
    ‖contribution x n k‖ ≤ 1/((k:ℝ)+1)^2 := by
  let z := ((k:ℝ)+1)*x
  have hz : 0 < z := by unfold z; positivity
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have hl : 0 ≤ 1-exp (-z*n) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (by positivity)))
  change ‖z/(exp z-1) * (1-exp (-z*n)) * (1/((k:ℝ)+1)^2)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left hl (ratio_bounds hz).2).trans (sub_le_self _ (exp_pos _).le))

theorem grid_bound (n : ℕ) (hx : 0 < x) :
    x * ∑ i ∈ range n, loss (x*((i:ℝ)+1)) ≤ zetaTwo := by
  exact hasSum_le (fun k => (le_abs_self _).trans (dominated n k hx))
    (grid_sum n hx) inverse_squares.hasSum

theorem grid_limit {α : Type*} {l : Filter α} {u : α → ℝ} {n : α → ℕ}
    (hpos : ∀ᶠ a in l, 0 < u a) (hu : Tendsto u l (𝓝 0))
    (ht : Tendsto (fun a => u a * n a) l atTop) :
    Tendsto (fun a => u a * ∑ i ∈ range (n a), loss (u a*((i:ℝ)+1))) l (𝓝 zetaTwo) := by
  have point (k : ℕ) :
      Tendsto (fun a => contribution (u a) (n a) k) l (𝓝 (1/((k:ℝ)+1)^2)) := by
    let j := (k:ℝ)+1
    have hj : 0 < j := by unfold j; positivity
    have hs := hu.const_mul j
    rw [mul_zero] at hs
    have ha : Tendsto (fun a => j*u a/(exp (j*u a)-1)) l (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
        (hpos.mono (fun a h => (ratio_bounds (mul_pos hj h)).1))
        (hpos.mono (fun a h => (ratio_bounds (mul_pos hj h)).2))
      simpa using hs.const_sub 1
    have hb := (tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hj)).const_sub 1
    simpa only [contribution,Function.comp_apply,neg_mul,mul_assoc,sub_zero,one_mul,j]
      using (ha.mul hb).mul_const (1/j^2)
  have h := tendsto_tsum_of_dominated_convergence inverse_squares point
    (hpos.mono fun a h k => dominated (n a) k h)
  exact h.congr' (hpos.mono fun a h => (grid_sum (n a) h).tsum_eq)

end NumberTheory.Counting.SelfPowers
