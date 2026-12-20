module

public import ArithmeticDerivative.Conjectures.CollisionScales.Endpoints
public import ArithmeticDerivative.Conjectures.CollisionEdge.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Realizing a prescribed relative gap

Choose the reduced rates on the line (log 4)α + (log 27)β = 1 with
α - β = rτ. These give the required drop. Zero values of r or τ can
then be reached by approximation without weakening the output bound.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Scale

open Real Filter Topology Edge

variable {m : ℕ} {r τ ε : ℝ}

def Hit (m K : ℕ) (ε r τ : ℝ) : Prop :=
  ∃ n c, RateHit rule m K r ε n c ∧
    |relativeScale (c*n) (c*(n+1)) - τ| < ε ∧ |gapExponent (c*n) (c*(n+1)) - 1| < ε

theorem positive (hm : 0 < m) (hr : 0 < r) (hu : r ≤ topRate) (ht : 0 < τ)
    (hw : r * τ ≤ topRate) (K : ℕ) (hε : 0 < ε) : Hit m K ε r τ := by
  let β := (1 - log 4 * (r*τ)) / (log 4 + log 27)
  have hp := add_pos pos4 pos27
  have hb : 0 ≤ β := by
    apply div_nonneg _ hp.le
    rw [sub_nonneg,← top_four]
    exact mul_le_mul_of_nonneg_left hw pos4.le
  have he : (log 4 + log 27) * β = 1 - log 4 * (r*τ) :=
    mul_div_cancel₀ _ hp.ne'
  obtain ⟨n,hn,h₁,h₂⟩ := neighbors_on_line (add_nonneg hb (mul_pos hr ht).le) hb
    (by linarith only [he])
  have hd := drop_scale hn h₁ h₂
  rw [add_sub_cancel_left] at hd
  obtain ⟨c,hc,hm',he',hv⟩ := multiplier hm hr hu ht hn hd
  have hs : Tendsto (fun i => slope rule (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 (r*τ)) :=
    hd.congr' (he'.mono fun _ h => by rw [← h])
  have hl : Tendsto (fun i => log (n i) / log (n i)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(log_top hn).eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self hi.ne').symm
  have hn' := tendsto_atTop_mono (fun i => Nat.le_succ (n i)) hn
  have hx := (endpoint hn hc hn hl h₁ ht hs hv).1
  obtain ⟨hy,hz⟩ := endpoint hn hc hn' (succ_ratio hn).2 h₂ ht hs hv
  obtain ⟨hf,hg⟩ := scales hn hc ht hv hz
  have hh := hits_of_rates hr hn hc hm' he' hx hy K hε
  obtain ⟨i,hi,hf',hg'⟩ := (hh.and ((Metric.tendsto_nhds.mp hf ε hε).and
    (Metric.tendsto_nhds.mp hg ε hε))).exists
  exact ⟨_,_,hi,by rwa [← Real.dist_eq],by rwa [← Real.dist_eq]⟩

theorem hit (hm : 0 < m) (hr : 0 ≤ r) (hu : r ≤ topRate) (ht : 0 ≤ τ)
    (hw : r * τ ≤ topRate) (K : ℕ) (hε : 0 < ε) : Hit m K ε r τ := by
  have hε' := half_pos hε
  have h₁ : ∃ s, 0 < s ∧ s ≤ topRate ∧ s * τ ≤ topRate ∧ |r-s| < ε/2 := by
    rcases hr.eq_or_lt with h | h
    · subst r
      obtain ⟨s,hs,h'⟩ := exists_between (lt_min hε'
        (lt_min topRate_pos (div_pos topRate_pos (show 0 < τ+1 by positivity))))
      obtain ⟨he,ht'⟩ := lt_min_iff.mp h'
      obtain ⟨hu',hv⟩ := lt_min_iff.mp ht'
      rw [lt_div_iff₀ (by positivity),mul_add,mul_one] at hv
      exact ⟨s,hs,hu'.le,by linarith,by rwa [zero_sub,abs_neg,abs_of_pos hs]⟩
    exact ⟨r,h,hu,hw,by rwa [sub_self,abs_zero]⟩
  obtain ⟨s,hs,hs',hw',he⟩ := h₁
  have h₂ : ∃ t, 0 < t ∧ s*t ≤ topRate ∧ |τ-t| < ε/2 := by
    rcases ht.eq_or_lt with h | h
    · subst τ
      obtain ⟨t,hp,h'⟩ := exists_between (lt_min hε' (div_pos topRate_pos hs))
      obtain ⟨hl,hg⟩ := lt_min_iff.mp h'
      exact ⟨t,hp,by rw [mul_comm]; exact ((lt_div_iff₀ hs).mp hg).le,
        by rwa [zero_sub,abs_neg,abs_of_pos hp]⟩
    exact ⟨τ,h,hw',by rwa [sub_self,abs_zero]⟩
  obtain ⟨t,ht',hg,hq⟩ := h₂
  obtain ⟨n,c,g,ha,hb⟩ := positive hm hs hs' ht' hg K hε'
  refine ⟨n,c,g.move he,?_,hb.trans (half_lt_self hε)⟩
  rw [abs_lt] at ha hq ⊢
  constructor <;> linarith

end ArithmeticDerivative.Collision.Ordinary.Scale
