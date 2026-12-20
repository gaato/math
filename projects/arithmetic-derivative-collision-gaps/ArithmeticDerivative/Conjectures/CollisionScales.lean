module

public import ArithmeticDerivative.Conjectures.CollisionScales.Realization
import Mathlib.Tactic.Positivity

/-!
# The sharp scale for relative gaps

Fix a rate r in [0,H] for the ordinary derivative, H = 1 / log 4.
In units of log log b / log b, a finite limiting relative gap τ
is possible exactly when τ ≥ 0 and rτ ≤ H. In fact, the coefficient
can track an arbitrary sequence of targets in that range.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology Edge

variable {a b m : ℕ → ℕ} {r τ : ℝ}

/-- The original rate conditions, plus convergence of the scaled relative gap. -/
def RelativeLimit (m : ℕ → ℕ) (r τ : ℝ) : Prop :=
  ∃ a b, RateSequence rule m r a b ∧
    Tendsto (fun i => relativeScale (a i) (b i)) atTop (𝓝 τ)

/-- No convergence of the gap coefficient is needed for the upper bound. -/
theorem relative_eventually_lt (hp : ∀ᶠ i in atTop,
    0 < a i ∧ a i < b i ∧ (a i).gcd (b i) = b i-a i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 r)) (hr₀ : 0 < r)
    (hτ : topRate / r < τ) : ∀ᶠ i in atTop, relativeScale (a i) (b i) < τ := by
  filter_upwards [hp,(loglog_top hb).eventually (eventually_ge_atTop 1),
    hr.eventually_const_lt hr₀,
    ((tendsto_const_nhds (x := topRate)).div hr hr₀.ne').eventually_lt_const hτ]
    with i hi hl hs hu
  obtain ⟨ha,hab,hg,he⟩ := hi
  exact lt_of_le_of_lt ((le_div_iff₀ hs).mpr
    (by rw [mul_comm]; exact product_le ha hab hg he hl)) hu

theorem RelativeLimit.bounds (h : RelativeLimit m r τ) :
    0 ≤ r ∧ r ≤ topRate ∧ 0 ≤ τ ∧ r * τ ≤ topRate := by
  obtain ⟨a,b,s,ht⟩ := h
  have hb := tendsto_atTop_mono (fun i => (s.1 i).2.1.le) s.2.1
  have hr := s.2.2.2.2.2
  have hi : r ∈ Set.Icc 0 topRate := by
    refine isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall fun i => ?_)
    rw [← spectrum_eq]
    exact ordinary_rule.rate_mem ((s.1 i).1.trans (s.1 i).2.1)
  refine ⟨hi.1,hi.2,ge_of_tendsto ht ?_,le_of_tendsto (hr.mul ht) ?_⟩
  · filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 0)] with i hl
    exact div_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg _)) hl
  filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 1)] with i hl
  obtain ⟨ha,hab,_,hg,_,he⟩ := s.1 i
  exact product_le (zero_lt_one.trans ha) hab hg (by exact_mod_cast he) hl

/-- One may prescribe the coefficient separately at every stage, up to an
error tending to zero. The gap still has exponent one. -/
theorem track_relative (hm : ∀ i, 0 < m i) (hr : 0 ≤ r) (hu : r ≤ topRate)
    (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, r * t i ≤ topRate) :
    ∃ a b, RateSequence rule m r a b ∧
      Tendsto (fun i => relativeScale (a i) (b i) - t i) atTop (𝓝 0) ∧
      Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 1) := by
  let e (i : ℕ) := ((i:ℝ)+1)⁻¹
  have h₀ : Tendsto e atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  choose n c g hl hg using fun i => Scale.hit (hm i) hr hu (ht i) (hw i) i
    (by unfold e; positivity : 0 < e i)
  refine ⟨_,_,rateSequence_of_hits h₀ g,?_,?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq,sub_zero]; exact (hl i).le) h₀)
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact (hg i).le) h₀)

/-- All finite joint limits, including both zero coordinates and the sharp edge. -/
theorem relative_iff (hm : ∀ i, 0 < m i) (r τ : ℝ) :
    RelativeLimit m r τ ↔ 0 ≤ r ∧ r ≤ topRate ∧ 0 ≤ τ ∧ r * τ ≤ topRate := by
  refine ⟨RelativeLimit.bounds,?_⟩
  rintro ⟨hr,hu,ht,hw⟩
  obtain ⟨a,b,s,hl,_⟩ := track_relative hm hr hu (fun _ => τ) (fun _ => ht) (fun _ => hw)
  refine ⟨a,b,s,?_⟩
  simpa using hl.add_const τ

/-- At zero the coefficient may also tend to infinity, with all the
original conditions, even the unbounded-output condition. -/
theorem relative_unbounded (hm : ∀ i, 0 < m i) :
    ∃ a b, RateSequence rule m 0 a b ∧
      Tendsto (fun i => relativeScale (a i) (b i)) atTop atTop ∧
      Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 1) := by
  obtain ⟨a,b,s,hl,hg⟩ := track_relative hm le_rfl topRate_pos.le (fun i => (i:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ => by rw [zero_mul]; exact topRate_pos.le)
  refine ⟨a,b,s,?_,hg⟩
  simpa using hl.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ))

end ArithmeticDerivative.Collision.Ordinary
