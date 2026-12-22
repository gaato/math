module

public import ArithmeticDerivative.Concentration.Windows.Bending
public import ArithmeticDerivative.Concentration.Windows.WeightedPhases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common curvature bound for the mean gap counts
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open NumberTheory.Distribution.Moving

variable {m K : ℕ} {a r s t : ℝ} {p : ℝ → ℚ → ℝ}

def phaseAt (m : ℕ) (a t : ℝ) := log (t*unitScale m) / log (base a)

def phaseSize (m : ℕ) (a y : ℝ) := base a ^ y / unitScale m

theorem phaseSize_pos (m : ℕ) (a y : ℝ) : 0 < phaseSize m a y :=
  div_pos (rpow_pos_of_pos (base_pos a) y) (unit_pos m)

theorem phaseAt_size (m : ℕ) (ha : topRate < a) (y : ℝ) :
    phaseAt m a (phaseSize m a y) = y := by
  rw [phaseAt,phaseSize,div_mul_cancel₀ _ (unit_pos m).ne',log_rpow (base_pos a),
    mul_div_cancel_right₀ _ (log_pos (base_gt ha)).ne']

theorem phaseAt_sample (m : ℕ) (ha : topRate < a) (ht : 0 < t) (k : ℕ) :
    sampleX a (phaseAt m a t) k = limitX m a k t := by
  rw [sampleX,phaseAt,rpow_def_of_pos (base_pos a),mul_div_cancel₀ _
    (log_pos (base_gt ha)).ne',exp_log (mul_pos ht (unit_pos m)),limitX,size_eq,mul_assoc]

def gain (a t : ℝ) := countingProfile a (2*t) - countingProfile a t

def gapProfile (m : ℕ) (a : ℝ) (p : ℝ → ℚ → ℝ) (d : ℚ) (t : ℝ) :=
  p (phaseAt m a t) d * gain a t

def groupProfile (m : ℕ) (a : ℝ) (p : ℝ → ℚ → ℝ) (D : Finset ℚ) (t : ℝ) :=
  ∑ d ∈ D, gapProfile m a p d t

def selected (D : Finset ℚ) (k i : ℕ) : Prop := (i:ℚ) / 2^k ∈ D

private theorem selected_count (S : Finset ℕ) (k : ℕ) (D : Finset ℚ) (v : ℝ) :
    (∑ d ∈ D, frequency S k d) * ((starts S).card / v) = hits (selected D k) S / v := by
  have h : ∑ d ∈ D, frequency S k d = hits (selected D k) S / (starts S).card := by
    rw [frequency_sum,hits]
    congr 3
    ext i
    rw [mem_filter,mem_filter]
    rfl
  rw [h,← mul_div_assoc]
  rcases (starts S).card.eq_zero_or_pos with hz|hz
  · simp [hits,card_eq_zero.mp hz]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem PhaseWeights.count_limit (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (ht : 0 < t) (D : Finset ℚ) :
    Tendsto (cesaro fun k => sampleHits m K a k (selected D k) t) atTop
      (𝓝 (groupProfile m a p D t)) := by
  let S (k : ℕ) := block m K a (limitX m a k t)
  let F (d : ℚ) (k : ℕ) := frequency (S k) k d
  have hf (d : ℚ) : Tendsto (cesaro (F d)) atTop (𝓝 (p (phaseAt m a t) d)) := by
    simpa only [phaseAt_sample m ha ht,id_eq,S,F] using (hp (phaseAt m a t)).1.pointwise d
  have hg : Tendsto (fun k => ((starts (S k)).card:ℝ)/Phase.scale m a k) atTop (𝓝 (gain a t)) :=
    start_phase_eq hm K ha tendsto_id ht (X := fun k => limitX m a k t) (window_phase m ha ht)
  have hb (k : ℕ) : (∑ d ∈ D, F d k) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sum_nonneg fun d _ => (frequency_mem (S k) k d).1,frequency_sum_le (S k) k D⟩
  have h := weighted_mean hb (cesaro_sum D (F := F) (x := p (phaseAt m a t))
    (fun d _ => hf d)) hg
  simp only [F,selected_count] at h
  rw [Finset.sum_mul] at h
  exact h

theorem PhaseWeights.group_continuous (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (ht : 0 < t) (D : Finset ℚ) :
    ContinuousAt (groupProfile m a p D) t := by
  have hc : ContinuousAt (phaseAt m a) t :=
    (((continuousAt_id.mul_const (unitScale m)).log (mul_pos ht (unit_pos m)).ne').div_const _)
  have hg : ContinuousAt (gain a) t :=
    ((counting_continuous ha (by positivity : 0 < 2*t)).comp
      (continuousAt_id.const_mul _)).sub (counting_continuous ha ht)
  exact tendsto_finsetSum D (f := gapProfile m a p) fun d _ =>
    ((((hp.continuous hm ha d).continuousAt).comp hc).mul hg).tendsto

private theorem cesaro_twice {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (cesaro f) atTop (𝓝 x)) :
    Tendsto (cesaro (fun k => 2*f k)) atTop (𝓝 (2*x)) :=
  (h.const_mul 2).congr fun _ => by rw [cesaro,cesaro,← mul_sum,mul_div_assoc]

/-- The same majorant works for every finite set of lengths, including
sets chosen according to the signs of changes of individual weights. -/
theorem PhaseWeights.group_bend (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (hr : 0 < r) (hrs : r < s) (he : s-r = t-s)
    (D : Finset ℚ) :
    |bend (groupProfile m a p D) r s t| ≤ bend (envelope (countingProfile a)) r s t := by
  have hs := hr.trans hrs
  have ht : 0 < t := by linarith
  have h₀ {x : ℝ} (hx : 0 < x) : Tendsto (fun k => envelope (whole m K a k) x)
      atTop (𝓝 (envelope (countingProfile a) x)) :=
    ((whole_limit hm K ha hx).add (whole_limit hm K ha (mul_pos zero_lt_two hx))).const_mul 2
  have hv : Tendsto (fun k => bend (envelope (whole m K a k)) r s t)
      atTop (𝓝 (bend (envelope (countingProfile a)) r s t)) :=
    (((h₀ hs).const_mul 2).sub (h₀ hr)).sub (h₀ ht)
  have hw : Tendsto (cesaro fun k => bend (sampleHits m K a k (selected D k)) r s t)
      atTop (𝓝 (bend (groupProfile m a p D) r s t)) :=
    cesaro_sub (cesaro_sub (cesaro_twice (hp.count_limit hm ha hs D))
      (hp.count_limit hm ha hr D)) (hp.count_limit hm ha ht D)
  apply le_of_forall_pos_le_add
  intro ε hε
  have he' := sample_bend hm K ha hr hrs he hε
  rw [abs_le]
  constructor
  · apply cesaro_le (cesaro_of_limit (hv.add_const ε).neg) hw
    exact he'.mono fun k hk => (abs_le.mp (hk (selected D k))).1
  apply cesaro_le hw (cesaro_of_limit (hv.add_const ε))
  exact he'.mono fun k hk => (abs_le.mp (hk (selected D k))).2

end ArithmeticDerivative.Collision.Ordinary.Windows
