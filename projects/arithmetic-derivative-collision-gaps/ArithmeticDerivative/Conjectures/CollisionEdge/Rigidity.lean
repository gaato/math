module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Necessary
public import ArithmeticDerivative.Conjectures.CollisionEdge.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The power of two forced on the lower boundary

If the two deficits exhaust the supporting inequality, the gap
and the largest common power of two are both b / (log b)^(1+o(1)).
The same holds when the right deficit alone tends to its least limit.
No assumption relating the gap to the gcd is needed.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {a b z : ℕ → ℕ} {v : ℕ → ℝ} {x y : ℝ}

private theorem small {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < log 27 * topRate - 1 ∧ ε*u < t := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := h.mul_const u
  rw [zero_mul] at hm
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and ((h.eventually_lt_const
    (sub_pos.mpr one_lt_cost)).and (hm.eventually_lt_const ht))).exists

/-- At any finite right loss the gap is at most b/(log b)^t
eventually for every fixed t below one. -/
theorem log_separation (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y))
    {t : ℝ} (ht : t < 1) :
    ∀ᶠ i in atTop, t * log (log (b i)) < log (b i) - log ↑(b i-a i : ℕ) := by
  obtain ⟨ε,hε,_,hs⟩ := small (sub_pos.mpr ht) y
  have h := (hy.const_mul ε).sub ((loglog_top hb).const_div_atTop (log topRate + log ε))
  rw [sub_zero] at h
  filter_upwards [h.eventually_lt_const hs,
    (loglog_top hb).eventually (eventually_gt_atTop 0)] with i hi hl
  obtain ⟨ha,hab,he⟩ := hp i
  simp only [secondRate,← mul_div_assoc,← sub_div] at hi
  rw [div_lt_iff₀ hl] at hi
  linarith only [hi,transfer ha hab he hε]

/-- Use equality on the supporting line. The squeeze also applies to
any intermediate quantity, for example the gcd. -/
theorem boundary_size (budget : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hv : ∀ i, deficit (a i) ≤ v i)
    (hx : Tendsto (fun i => v i / log (log (b i))) atTop (𝓝 x))
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y))
    (hxy : log 4*x + log 27*y = log 27 * topRate)
    (hz : ∀ i, ordProj[2] ((a i).gcd (b i)) ≤ z i ∧ z i ≤ b i-a i) :
    Tendsto (fun i => (log (b i) - log (z i)) / log (log (b i))) atTop (𝓝 1) := by
  have hl := (loglog_top hb).eventually (eventually_gt_atTop 0)
  refine tendsto_order.mpr ⟨fun t ht => ?_,fun t ht => ?_⟩
  · filter_upwards [hl,log_separation hp hb hy ht] with i hi hs
    have hz₀ := (Nat.ordProj_pos _ 2).trans_le (hz i).1
    exact (lt_div_iff₀ hi).mpr (hs.trans_le (sub_le_sub_left
      (log_le_log (Nat.cast_pos.mpr hz₀) (Nat.cast_le.mpr (hz i).2)) _))
  obtain ⟨ε,hε,he,hs⟩ := small
    (mul_pos (sub_pos.mpr one_lt_cost) (sub_pos.mpr ht)) (y+t)
  let q := log 27*topRate - ε - 1
  have hq : 0 < q := by unfold q; linarith only [he]
  have ht' : log 4*x + (log 27+ε)*y < 1+q*t := by
    unfold q
    linarith only [hs,hxy]
  have hu := ((hx.const_mul (log 4)).add (hy.const_mul (log 27+ε))).add
    ((loglog_top hb).const_div_atTop (log 2 - log topRate - log ε))
  rw [add_zero] at hu
  have hg := relative_gap hp (rate_of_second hb hy)
  obtain ⟨N,hN⟩ := dyadic_bound budget hε
  filter_upwards [hl,hu.eventually_lt_const ht',gap_small hg hb N,
    gap_small hg hb 2] with i hi hu' hn h₂
  obtain ⟨ha,hab,heq⟩ := hp i
  have h₁ := hN (a i) (b i) ha hab (by omega) hn heq
  have h₃ := mul_le_mul_of_nonneg_left (hv i) pos4.le
  have h₄ := mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr (Nat.ordProj_pos _ 2)) (Nat.cast_le.mpr (hz i).1)) hq.le
  simp only [secondRate,← mul_div_assoc,← add_div] at hu'
  rw [div_lt_iff₀ hi] at hu' ⊢
  apply (mul_lt_mul_iff_right₀ hq).mp
  unfold q at *
  linarith only [h₁,transfer ha hab heq hε,h₃,h₄,hu']

/-- The least possible right loss alone forces these sizes. -/
theorem corner_size (budget : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 (topRate - coprimeBound)))
    (hz : ∀ i, ordProj[2] ((a i).gcd (b i)) ≤ z i ∧ z i ≤ b i-a i) :
    Tendsto (fun i => (log (b i) - log (z i)) / log (log (b i))) atTop (𝓝 1) :=
  boundary_size budget hp hb (v := fun i => deficit (b i))
    (fun i => order (hp i).1 (hp i).2.1 (hp i).2.2) hy hy
    (by rw [← add_mul,corner]) hz

/-- At the smallest right loss, the leading coefficient of the gap
vanishes. The power of log b in its denominator still tends to one. -/
theorem corner_scale (budget : Height.PairBudget)
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 (topRate - coprimeBound))) :
    Tendsto (fun i => relativeScale (a i) (b i)) atTop (𝓝 0) := by
  have hs := corner_size budget hp hb hy (z := fun i => b i-a i) fun i => by
    obtain ⟨_,h₁,h₂,_⟩ := gap_sandwich (hp i).1 (hp i).2.1 (hp i).2.2
    exact ⟨h₁.trans h₂,le_rfl⟩
  have hr := rate_of_second hb hy
  have hc := hr.const_mul (log 4)
  rw [top_four] at hc
  have hl := (loglog_top hb).eventually (eventually_gt_atTop 0)
  have hn : ∀ᶠ i in atTop, 0 ≤ relativeScale (a i) (b i) := by
    filter_upwards [hl] with i hi
    exact div_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg _)) hi.le
  refine tendsto_order.mpr ⟨fun t ht => hn.mono fun _ hi => ht.trans_le hi, fun t ht => ?_⟩
  let ε := min (t/4) ((log 27*topRate-1)/2)
  have he : 0 < ε := lt_min (by positivity) (half_pos (sub_pos.mpr one_lt_cost))
  have hm : 1 ≤ log 27*topRate-ε := by
    linarith only [one_lt_cost,show ε ≤ (log 27*topRate-1)/2 from min_le_right ..]
  have ht' : ε < t/2 := by
    linarith only [ht,show ε ≤ t/4 from min_le_left ..]
  have hu := ((hy.const_mul (log 4+log 27)).add
    ((loglog_top hb).const_div_atTop (log 2))).sub (hs.const_mul (log 27*topRate-ε))
  rw [corner,add_zero,mul_one,sub_sub_cancel] at hu
  have hg := relative_gap hp hr
  obtain ⟨N,hN⟩ := relative_bound budget he hm
  filter_upwards [hl,hu.eventually_lt_const ht',gap_small hg hb N,
    gap_small hg hb 2,hc.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),hn]
    with i hi hu' hd h₂ hc' hn'
  obtain ⟨ha,hab,heq⟩ := hp i
  have h₁ := hN (a i) (b i) ha hab (by omega) hd heq
  have h₃ : rate rule (b i) * relativeScale (a i) (b i) ≤
      (deficit (b i)-deficit (a i))/log (log (b i)) := by
    rw [product (by omega),separation ha hab heq]
    apply div_le_div_of_nonneg_right _ hi.le
    unfold deficit
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab.le)) topRate_pos.le]
  have h₄ := (mul_le_mul_of_nonneg_right hc'.le hn').trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ pos4.le :
    log 4 * rate rule (b i) * relativeScale (a i) (b i) ≤
      log 4 * ((deficit (b i)-deficit (a i))/log (log (b i))))
  simp only [secondRate,← mul_div_assoc,← add_div,← sub_div] at hu'
  rw [← mul_div_assoc,le_div_iff₀ hi] at h₄
  rw [div_lt_iff₀ hi] at hu'
  apply (mul_lt_mul_iff_left₀ hi).mp
  linarith only [h₁,h₄,hu']

end ArithmeticDerivative.Collision.Ordinary.Edge
