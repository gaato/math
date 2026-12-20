module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Approach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower supporting line and the optimal one-sided bound
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {a b : ℕ → ℕ} {v : ℕ → ℝ} {x y : ℝ}

private theorem with_slack (h : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hv : ∀ i, deficit (a i) ≤ v i)
    (hx : Tendsto (fun i => v i / log (log (b i))) atTop (𝓝 x))
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y))
    {ε : ℝ} (he : 0 < ε) (ht : 1 ≤ log 27 * topRate - ε) :
    log 27 * topRate - ε ≤ log 4 * x + (log 27 + (log 27 * topRate - ε) * ε) * y := by
  obtain ⟨N,hN⟩ := relative_bound h he ht
  have hg := relative_gap hp (rate_of_second hb hy)
  let q := log 27 * topRate - ε
  let C := log 2 - q*(log topRate + log ε)
  have hu := ((hx.const_mul (log 4)).add
    (hy.const_mul (log 27 + q*ε))).add ((loglog_top hb).const_div_atTop C)
  rw [add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [gap_small hg hb N, gap_small hg hb 2,
    (loglog_top hb).eventually (eventually_gt_atTop 0)] with i hi hi' hl
  obtain ⟨ha,hab,hc⟩ := hp i
  have h₁ := hN (a i) (b i) ha hab (by omega) hi hc
  have h₂ := mul_le_mul_of_nonneg_left (transfer ha hab hc he)
    (zero_le_one.trans ht)
  have h₃ := mul_le_mul_of_nonneg_left (hv i) pos4.le
  simp only [secondRate,← mul_div_assoc,← add_div]
  rw [le_div_iff₀ hl]
  unfold C q
  linarith only [h₁,h₂,h₃]

theorem supporting_line (h : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hv : ∀ i, deficit (a i) ≤ v i)
    (hx : Tendsto (fun i => v i / log (log (b i))) atTop (𝓝 x))
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) :
    log 27 * topRate ≤ log 4 * x + log 27 * y := by
  have ht : Tendsto (fun ε : ℝ => log 27 * topRate - ε) (𝓝[>] 0)
      (𝓝 (log 27 * topRate)) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_sub (log 27 * topRate)
  have hu : Tendsto (fun ε : ℝ => log 4 * x + (log 27 + (log 27 * topRate - ε)*ε)*y)
      (𝓝[>] 0) (𝓝 (log 4 * x + log 27 * y)) := by
    simpa using (((ht.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).const_add
      (log 27)).mul_const y).const_add (log 4 * x)
  apply le_of_tendsto_of_tendsto ht hu
  filter_upwards [self_mem_nhdsWithin,ht.eventually_const_lt one_lt_cost] with ε he he'
  exact with_slack h hp hb hv hx hy he he'.le

/-- Any collision sequence with a finite second-order limit at the
larger input satisfies the sharp lower bound, with no restriction on
its gap, gcd or output growth. -/
theorem lower (h : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) :
    topRate - coprimeBound ≤ y := by
  have hv (i) : deficit (a i) ≤ deficit (b i) := order (hp i).1 (hp i).2.1 (hp i).2.2
  have he := supporting_line h hp hb hv hy hy
  apply le_of_mul_le_mul_left _ (add_pos pos4 pos27)
  rw [corner,add_mul]
  exact he

end ArithmeticDerivative.Collision.Ordinary.Edge
