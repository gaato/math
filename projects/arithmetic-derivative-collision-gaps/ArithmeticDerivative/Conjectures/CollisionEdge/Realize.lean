module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Tuning
public import ArithmeticDerivative.Conjectures.CollisionGaps.Tracking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing both second-order limits

We first take different adjacent rates so that the multiplier has a
large supply of slope. Approaching the diagonal from this side keeps
the first-order limits and the divisibilities intact.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {m : ℕ} {α β t x y ε : ℝ}

/-- At a positive target rate a large common output follows from the right rate. -/
theorem hits_of_rates {r : ℝ} {n c : ℕ → ℕ} (hr₀ : 0 < r)
    (hn : Tendsto n atTop atTop) (hc : ∀ i, 0 < c i) (hm' : ∀ i, m ∣ c i)
    (he : ∀ᶠ i in atTop, slope rule (c i) = decline (n i))
    (hr : Tendsto (fun i => rate rule (c i*n i)) atTop (𝓝 r))
    (hr' : Tendsto (fun i => rate rule (c i*(n i+1))) atTop (𝓝 r))
    (K : ℕ) (hε : 0 < ε) : ∀ᶠ i in atTop, RateHit rule m K r ε (n i) (c i) := by
  have hn' := tendsto_atTop_mono (fun i => Nat.le_succ (n i)) hn
  have hb' := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (n i+1) (hc i)) hn'
  have hok : ∀ᶠ i in atTop, K + 1 < n i ∧ K * (c i*(n i+1)) < D (c i*(n i+1)) := by
    have hy' := (hr'.eventually_const_lt (half_lt_self hr₀))
    filter_upwards [hn.eventually (eventually_gt_atTop (K+1)),hy',
      ((log_top hb').const_mul_atTop (half_pos hr₀)).eventually
        (eventually_gt_atTop (K:ℝ))] with i hi hi' hi''
    have hp := hc i
    have ht' := log_pos (show (1:ℝ) < ↑(c i*(n i+1)) by
      exact_mod_cast (show 1 < c i*(n i+1) from
        (by omega : 1 < n i+1).trans_le (Nat.le_mul_of_pos_left _ hp)))
    simp only [rate,rule,Int.cast_natCast] at hi'
    have hx' := hi''.trans ((lt_div_iff₀ ht').mp hi')
    rw [lt_div_iff₀ (by positivity)] at hx'
    exact ⟨hi, by exact_mod_cast hx'⟩
  filter_upwards [he,hok,Metric.tendsto_nhds.mp hr ε hε,
    Metric.tendsto_nhds.mp hr' ε hε] with i hi hok' hu₁ hu₂
  have heq : rule (c i*n i) = rule (c i*(n i+1)) := by
    exact_mod_cast (scaled_iff (hc i)).mpr hi
  rw [Real.dist_eq] at hu₁ hu₂
  refine ⟨hok'.1,hc i,hm' i,⟨_,ordinary_rule.common_value heq⟩,heq,?_,hu₁,hu₂⟩
  rw [heq,rule,abs_of_nonneg (by positivity)]
  exact_mod_cast hok'.2

/-- Use a single index for all the estimates at the given precision. -/
def Hit (m K : ℕ) (ε x y : ℝ) : Prop :=
  ∃ n c, RateHit rule m K topRate ε n c ∧
    |secondRate (c*n) - x| < ε ∧ |secondRate (c*(n+1)) - y| < ε

private theorem off_diagonal (hm : 0 < m) (K : ℕ) (hε : 0 < ε)
    (hb : 0 ≤ β) (ha : β < α) (hs : log 4 * α + log 27 * β = 1) (ht : 0 ≤ t) :
    Hit m K ε (t + (topRate - α)) (t + (topRate - β)) := by
  obtain ⟨n,hn,h₁,h₂⟩ := neighbors_on_line (hb.trans ha.le) hb hs
  have hd := sub_pos.mpr ha
  have hu := drop_scale hn h₁ h₂
  obtain ⟨c,hc,hm',he,hv⟩ := tune hm ht hn hd hu
  have hs' : Tendsto (fun i => slope rule (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 (α-β)) :=
    hu.congr' (he.mono fun _ h => by rw [← h])
  have hl : Tendsto (fun i => log (n i) / log (n i)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(log_top hn).eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self hi.ne').symm
  have hn' := tendsto_atTop_mono (fun i => Nat.le_succ (n i)) hn
  have hx := shift hn hc hn hl h₁ hd hs' hv
  have hy := shift hn hc hn' (succ_ratio hn).2 h₂ hd hs' hv
  have ha' := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (n i) (hc i)) hn
  have hb' := tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (n i+1) (hc i)) hn'
  have hr := rate_of_second ha' hx
  have hr' := rate_of_second hb' hy
  have hh := hits_of_rates topRate_pos hn hc hm' he hr hr' K hε
  obtain ⟨i,hi,hl',hr''⟩ := (hh.and ((Metric.tendsto_nhds.mp hx ε hε).and
    (Metric.tendsto_nhds.mp hy ε hε))).exists
  exact ⟨_,_,hi,by rwa [← Real.dist_eq],by rwa [← Real.dist_eq]⟩

private theorem represent (h : EdgeRegion x y) (hxy : x < y) :
    ∃ α β t : ℝ, 0 ≤ β ∧ β < α ∧ log 4 * α + log 27 * β = 1 ∧ 0 ≤ t ∧
      t + (topRate-α) = x ∧ t + (topRate-β) = y := by
  let β := (1 - log 4 * (y-x)) / (log 4 + log 27)
  let α := β + (y-x)
  have hpos := add_pos pos4 pos27
  have he : (log 4 + log 27) * β = 1 - log 4 * (y-x) :=
    mul_div_cancel₀ _ hpos.ne'
  refine ⟨α,β,y-topRate+β,div_nonneg ?_ hpos.le,
    lt_add_of_pos_right _ (sub_pos.mpr hxy),?_,?_,?_,?_⟩
  · rw [sub_nonneg,← top_four]
    exact mul_le_mul_of_nonneg_left h.2.1 pos4.le
  · unfold α
    linarith only [he]
  · apply nonneg_of_mul_nonneg_right _ hpos
    linarith only [h.2.2,he,top_four]
  · unfold α; ring
  · ring

theorem hit (h : EdgeRegion x y) (hm : 0 < m) (K : ℕ) (hε : 0 < ε) :
    Hit m K ε x y := by
  suffices ∃ z, EdgeRegion x z ∧ x < z ∧ |z-y| < ε/2 by
    obtain ⟨z,hz,hx,hy⟩ := this
    obtain ⟨α,β,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := represent hz hx
    have hh := off_diagonal hm K (half_pos hε) h₁ h₂ h₃ h₄
    rw [h₅,h₆] at hh
    obtain ⟨n,c,g,ha,hb⟩ := hh
    refine ⟨n,c,g.move (by rw [sub_self,abs_zero]; exact half_pos hε),
      ha.trans (half_lt_self hε),?_⟩
    rw [abs_lt] at hb hy ⊢
    constructor <;> linarith
  rcases h.1.eq_or_lt with he | he
  · subst y
    obtain ⟨δ,hd,hu⟩ := exists_between (lt_min topRate_pos (half_pos hε))
    refine ⟨x+δ,⟨by linarith,by linarith [(lt_min_iff.mp hu).1],?_⟩,
      by linarith,by rw [add_sub_cancel_left,abs_of_pos hd]; exact (lt_min_iff.mp hu).2⟩
    exact h.2.2.trans (by linarith only [mul_pos pos27 hd])
  · exact ⟨y,h,he,by rw [sub_self,abs_zero]; exact half_pos hε⟩

end ArithmeticDerivative.Collision.Ordinary.Edge
