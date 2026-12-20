module

public import NumberTheory.Distribution.DyadicGaps.Shift
public import NumberTheory.Distribution.DyadicGaps.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No normalization at the spacing scale gives a limiting gap law

An upward jump in the scale increases a decreasing test on all
shared gaps in a fixed band. If this test converges, relative upward
jumps vanish, so the scale must cross two incompatible dyadic grids.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Real Filter Topology Finset

variable {s : ℕ → Finset ℕ} {w : ℕ → ℝ} {θ a b d v u : ℝ}

private def test (b x : ℝ) := max 0 (1 - max 0 x / b)

private theorem test_range (hb : 0 < b) (x : ℝ) : test b x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (le_max_left ..) hb.le))⟩

private theorem test_continuous (b : ℝ) : Continuous (test b) :=
  continuous_const.max (continuous_const.sub ((continuous_const.max continuous_id).div_const b))

private theorem test_mono (hb : 0 < b) : Antitone (test b) := by
  intro x y h
  exact max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_right (max_le_max le_rfl h) hb.le) _)

/-- A jump by a factor d gives a fixed increase throughout the band.
Elsewhere the change of the test is nonnegative. -/
private theorem gain (hb : 0 < b) (hd : 1 < d) (hv : 0 < v) (hu : d*v ≤ u)
    {t : Finset ℕ} (hr : 3*t.card ≤ 4*(band t v a b).card) (ha : 0 < a) :
    (starts t).card * average t v (test b) + (t.card:ℝ)*((a-a/d)/b)/2 ≤
      ∑ i ∈ starts t, test b (gap t i / u) := by
  have hd' := zero_lt_one.trans hd
  have h₁ := (lt_mul_of_one_lt_left hv hd).le.trans hu
  have h₂ := hv.trans_le h₁
  have he := div_pos (sub_pos.mpr (div_lt_self ha hd)) hb
  have h₃ : ((t.card:ℝ)*((a-a/d)/b))/2 ≤ (band t v a b).card * ((a-a/d)/b) := by
    have h : (t.card:ℝ) ≤ 2*(band t v a b).card := by
      exact_mod_cast (show t.card ≤ 2*(band t v a b).card by omega)
    linarith only [mul_le_mul_of_nonneg_right h he.le]
  rw [← score_eq t v (test_range hb),add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  apply h₃.trans
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show band t v a b ⊆ starts t from filter_subset ..) ?_)
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hi
    have h₄ := div_le_div_of_nonneg_left (Nat.cast_nonneg (gap t i)) (mul_pos hd' hv) hu
    rw [mul_comm d,← div_div] at h₄
    have h₅ : (gap t i:ℝ)/v/d ≤ (gap t i:ℝ)/v := div_le_self (ha.trans_le hl).le hd.le
    have h₆ : (gap t i:ℝ)/u ≤ b := h₄.trans (h₅.trans hh)
    have hf {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ b) : test b x = 1-x/b := by
      rw [test,max_eq_right hx,max_eq_right (sub_nonneg.mpr ((div_le_one hb).mpr hx'))]
    rw [hf (by positivity) h₆,hf (ha.trans_le hl).le hh,sub_sub_sub_cancel_left,← sub_div]
    apply div_le_div_of_nonneg_right _ hb.le
    have h₇ := div_le_self (sub_nonneg.mpr hl) hd.le
    rw [sub_div] at h₇
    linarith only [h₄,h₇]
  exact fun i _ _ => sub_nonneg.mpr (test_mono hb
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv h₁))

private theorem steps_of_limit (hs : Sliding s) (ht : Tendsto w atTop atTop)
    (hc : Tendsto (fun X => ((s X).card:ℝ)) atTop atTop) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ᶠ X : ℕ in atTop, 0 < (s X).card ∧
      3*(s X).card ≤ 4*(band (s X) (w X) a b).card)
    {c : ℝ} (hl : Tendsto (fun X : ℕ => average (s X) (w X) (test b)) atTop (𝓝 c))
    (d : ℝ) (hd : 1 < d) :
    ∀ᶠ X : ℕ in atTop, w (X+1) ≤ d*w X := by
  let e := (a-a/d)/b
  have he : 0 < e := div_pos (sub_pos.mpr (div_lt_self ha hd)) hb
  have hj := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at hj
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hr,
    hj.eventually (gt_mem_nhds (show 0 < e/4 by positivity)),
    (hc.atTop_mul_const he).eventually (eventually_gt_atTop 16)] with X hp hx hh hn
  by_contra! hu
  have hg := (gain hb hd hp hu.le hx.2 ha).trans
    (hs.compare X (w (X+1)) (test_range hb))
  have hi : ((starts (s X)).card:ℝ) ≤ (s X).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset ..))
  change average (s (X+1)) (w (X+1)) (test b) - average (s X) (w X) (test b) < e/4 at hh
  change 16 < ((s X).card:ℝ)*e at hn
  have hh' := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) (starts (s X)).card)
  unfold e at hh' he hn
  linarith only [hg,hh',hn,mul_le_mul_of_nonneg_right hi he.le]

/-- For sliding samples, even a data-dependent rescaling within
constant factors cannot make the consecutive-gap distribution converge. -/
theorem Concentrated.no_limit_scaled (h : Concentrated s θ) (hs : Sliding s)
    (h₀ : 0 < θ) (h₁ : θ < 1) (hw : ComparableScale w θ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ => average (s X) (w X) f) atTop (𝓝 c) := by
  obtain ⟨a,b,ha,hb,hr⟩ := h.band_bound h₀ h₁ hw
  by_cases hl : ∃ c : ℝ, Tendsto (fun X : ℕ => average (s X) (w X) (test b)) atTop (𝓝 c)
  · obtain ⟨c,hc⟩ := hl
    have ht := hw.tendsto h₀
    have hm := steps_of_limit hs ht (h.card_top h₁) ha hb hr hc
    exact h.no_limit_of_crosses (crosses_of_steps ht hm) h₁ hw
  exact ⟨test b,test_continuous b,test_range hb,not_exists.mp hl⟩

theorem Concentrated.no_limit_mean (h : Concentrated s θ) (hs : Sliding s)
    (h₀ : 0 < θ) (h₁ : θ < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ => average (s X) (meanGap (s X)) f) atTop (𝓝 c) :=
  h.no_limit_scaled hs h₀ h₁ (h.mean_scale h₀ h₁)

end NumberTheory.Distribution.DyadicGaps
