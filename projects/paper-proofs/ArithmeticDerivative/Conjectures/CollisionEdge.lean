module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Region
public import ArithmeticDerivative.Conjectures.CollisionEdge.Realize
public import ArithmeticDerivative.Conjectures.CollisionEdge.Rigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp second-order behavior of ordinary derivative collisions

At the top rate H = 1/log 4, divide H log n - D(n)/n by log log n.
The pair of finite limits for the two inputs ranges over a closed
region bounded by three lines. The construction is elementary.
The matching exclusion uses the two-point height bound.
See docs/collision-edge.md for both arguments and the dependencies.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology Edge

variable {m : ℕ → ℕ} {x y : ℝ}

/-- Every point of the region is realized with all the conditions of
the first-order theorem. No height theorem is needed in this direction. -/
theorem EdgeRegion.realize (h : EdgeRegion x y) (hm : ∀ i, 0 < m i) : EdgeLimit m x y := by
  let e (i : ℕ) := ((i:ℝ)+1)⁻¹
  have h₀ : Tendsto e atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  choose n c g hl hr using fun i => hit h (hm i) i (by unfold e; positivity : 0 < e i)
  refine ⟨_,_,rateSequence_of_hits h₀ g,?_,?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact (hl i).le) h₀)
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact (hr i).le) h₀)

/-- Exact two-dimensional spectrum at second order. -/
theorem edge_iff (budget : Height.PairBudget) (hm : ∀ i, 0 < m i) (x y : ℝ) :
    EdgeLimit m x y ↔
      x ≤ y ∧ y - x ≤ topRate ∧ log 27 * topRate ≤ log 4 * x + log 27 * y :=
  ⟨fun h => h.mem budget,fun h => EdgeRegion.realize h hm⟩

/-- Every allowed right loss can be attained on both sides at once, with
prescribed gap divisors. The construction uses no two-point estimate. -/
theorem diagonal_edge (hm : ∀ i, 0 < m i) (hy : topRate - coprimeBound ≤ y) :
    EdgeLimit m y y := by
  apply EdgeRegion.realize _ hm
  refine ⟨le_rfl,by simp [topRate_pos.le],?_⟩
  rw [← add_mul,← corner]
  exact mul_le_mul_of_nonneg_left hy (add_pos pos4 pos27).le

/-- Both inputs can approach the top rate at the sharp constant.
This construction works for every prescribed divisor sequence. -/
theorem sharp_edge (hm : ∀ i, 0 < m i) :
    EdgeLimit m (topRate - coprimeBound) (topRate - coprimeBound) :=
  diagonal_edge hm le_rfl

/-- The constructive direction of the one-sided classification. -/
theorem right_edge_realize (hy : topRate - coprimeBound ≤ y) :
    ∃ a b : ℕ → ℕ, (∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i)) ∧
      Tendsto b atTop atTop ∧ Tendsto (fun i => secondRate (b i)) atTop (𝓝 y) := by
  obtain ⟨a,b,g,_,hr⟩ := diagonal_edge (m := fun _ => 1) (fun _ => one_pos) hy
  refine ⟨a,b,?_,tendsto_atTop_mono (fun i => (g.1 i).2.1.le) g.2.1,hr⟩
  intro i
  obtain ⟨ha,hb,_,_,_,he⟩ := g.1 i
  exact ⟨zero_lt_one.trans ha,hb,by exact_mod_cast he⟩

/-- At the larger input the exact range is a half-line. For necessity
there is no assumption on the gap or even on the ratio of the inputs. -/
theorem right_edge_iff (budget : Height.PairBudget) (y : ℝ) :
    (∃ a b : ℕ → ℕ, (∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i)) ∧
      Tendsto b atTop atTop ∧ Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) ↔
      topRate - coprimeBound ≤ y :=
  ⟨fun ⟨_,_,hp,hb,hy⟩ => lower budget hp hb hy,right_edge_realize⟩

end ArithmeticDerivative.Collision.Ordinary
