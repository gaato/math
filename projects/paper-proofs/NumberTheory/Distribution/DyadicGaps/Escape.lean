module

public import NumberTheory.Distribution.DyadicGaps.Changing
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ruling out arbitrarily small or large divisors

If most observations lie in [a r, b r], convergence against all
bounded continuous tests precludes unbounded r. Two sequences of
widely separated intervals can be distinguished by a distance
function. If r approaches zero along a subsequence, it must approach
zero along the entire sequence.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Real Filter Topology Finset

variable {s : ℕ → Finset ℕ} {w r : ℕ → ℝ} {θ a b : ℝ}

/-- Convergence tested by every continuous function with values in [0,1]. -/
def Converges (s : ℕ → Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    ∃ c : ℝ, Tendsto (fun X : ℕ => average (s X) (w X) f) atTop (𝓝 c)

private def InseparableBands (r : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    (∃ᶠ X : ℕ in atTop, ∀ x ∈ Set.Icc (a*r X) (b*r X), f x = 0) →
    ¬ ∃ᶠ X : ℕ in atTop, ∀ x ∈ Set.Icc (a*r X) (b*r X), f x = 1

private theorem lower_average {t : Finset ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < t.card) (hr : 3*t.card ≤ 4*(band t u a b).card)
    {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x ∈ Set.Icc (a*(u/v)) (b*(u/v)), f x = 1) :
    3/4 ≤ average t v f := by
  have ht : band t u a b ⊆ starts t := filter_subset ..
  have h₁ := card_le_card ht
  have h₂ : (starts t).card ≤ t.card := card_le_card (filter_subset ..)
  have h₃ : (0:ℝ) < (starts t).card := by exact_mod_cast (show 0 < (starts t).card by omega)
  have h₄ : (∑ _i ∈ band t u a b, (1:ℝ)) ≤ ∑ i ∈ starts t, f (gap t i / v) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => (hf _).1))
    refine sum_le_sum fun i hi => le_of_eq (he _ ?_).symm
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hi
    rw [show (gap t i:ℝ)/v = gap t i/u*(u/v) by field_simp]
    exact ⟨mul_le_mul_of_nonneg_right hl (by positivity),mul_le_mul_of_nonneg_right hh (by positivity)⟩
  rw [sum_const,nsmul_eq_mul,mul_one] at h₄
  rw [average,le_div_iff₀ h₃]
  linarith only [h₄,Nat.cast_le (α := ℝ) |>.mpr h₂,
    show 3*(t.card:ℝ) ≤ 4*((band t u a b).card:ℝ) by exact_mod_cast hr]

private theorem inseparable (hl : Converges s w) (hw : ∀ᶠ X : ℕ in atTop, 0 < w X)
    (hr : ∀ᶠ X : ℕ in atTop, 0 < (s X).card ∧
      3*(s X).card ≤ 4*(band (s X) ((X:ℝ)^θ) a b).card) :
    InseparableBands (fun X => (X:ℝ)^θ/w X) a b := by
  intro f hf hu h₀ h₁
  obtain ⟨c,hc⟩ := hl f hf hu
  rcases lt_or_ge c (3/4) with h|h
  · obtain ⟨X,he,hp,hq,hs,hd⟩ := (h₁.and_eventually (hw.and ((eventually_gt_atTop 0).and
      (hr.and (hc.eventually (gt_mem_nhds h)))))).exists
    exact hd.not_ge (lower_average (by positivity) hp hs.1 hs.2 hu he)
  obtain ⟨X,he,hp,hq,hs,hd⟩ := (h₀.and_eventually (hw.and ((eventually_gt_atTop 0).and
    (hr.and (hc.eventually (lt_mem_nhds (show 1/2 < c by linarith))))))).exists
  have h₂ := lower_average (by positivity : 0 < (X:ℝ)^θ) hp hs.1 hs.2
    (f := fun x => 1-f x) (fun x => ⟨sub_nonneg.mpr (hu x).2,sub_le_self _ (hu x).1⟩)
    (fun x hx => by rw [he x hx,sub_zero])
  have hn : ((starts (s X)).card:ℝ) ≠ 0 := by
    intro hn
    rw [average,hn,div_zero] at h₂
    norm_num at h₂
  change 1/2 < average (s X) (w X) f at hd
  simp only [average,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self hn] at h₂ hd
  linarith

private theorem InseparableBands.bounded (h : InseparableBands r a b) (ha : 0 < a)
    (hr : ∀ᶠ X : ℕ in atTop, 0 ≤ r X) (hab : a ≤ b) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, r X ≤ B := by
  by_contra! hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  have step (x : ℕ) : ∃ y : ℕ, x < y ∧ b*r x+1 < a*r y := by
    have hf := hu (max 1 ((b*r x+1)/a)) (lt_of_lt_of_le one_pos (le_max_left ..))
    obtain ⟨y,hy,hh⟩ := (hf.and_eventually (eventually_gt_atTop x)).exists
    exact ⟨y,hh,(div_lt_iff₀' ha).mp (lt_of_le_of_lt (le_max_right ..) hy)⟩
  choose g hg using step
  let X : ℕ → ℕ := Nat.rec N (fun _ x => g x)
  have ht : StrictMono X := strictMono_nat_of_lt_succ fun i => (hg (X i)).1
  have hp (i : ℕ) : 0 ≤ r (X i) := hN _ (ht.monotone (Nat.zero_le i))
  have hh (i : ℕ) : b*r (X i)+1 < a*r (X (i+1)) := (hg _).2
  have hm : StrictMono (fun i => a*r (X i)) := by
    refine strictMono_nat_of_lt_succ fun i => lt_trans ?_ (hh i)
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_right hab (hp i)) one_pos
  have sep {i j : ℕ} (hi : i < j) : b*r (X i)+1 ≤ a*r (X j) :=
    (hh i).le.trans (hm.monotone hi)
  let E := ⋃ i : ℕ, Set.Icc (a*r (X (2*i))) (b*r (X (2*i)))
  have he : E.Nonempty := ⟨a*r (X (2*0)),Set.mem_iUnion.mpr ⟨0,le_rfl,
    mul_le_mul_of_nonneg_right hab (hp (2*0))⟩⟩
  let f := fun x : ℝ => min (Metric.infDist x E) 1
  apply h f ((Metric.continuous_infDist_pt E).min continuous_const)
    (fun _ => ⟨le_min Metric.infDist_nonneg zero_le_one,min_le_right ..⟩)
  · apply frequently_atTop.mpr
    intro n
    refine ⟨X (2*n),le_trans (by omega : n ≤ 2*n) (ht.id_le _),fun x hx => ?_⟩
    have hx' : x ∈ E := Set.mem_iUnion.mpr ⟨n,hx⟩
    simp [f,Metric.infDist_zero_of_mem hx']
  apply frequently_atTop.mpr
  intro n
  refine ⟨X (2*n+1),le_trans (by omega : n ≤ 2*n+1) (ht.id_le _),fun x hx => ?_⟩
  apply min_eq_right
  rw [Metric.le_infDist he]
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  rw [Real.dist_eq,le_abs]
  rcases le_or_gt i n with h'|h'
  · left
    linarith only [hx.1,hi.2,sep (show 2*i < 2*n+1 by omega)]
  right
  linarith only [hx.2,hi.1,sep (show 2*n+1 < 2*i by omega)]

private theorem InseparableBands.away (h : InseparableBands r a b) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ᶠ X : ℕ in atTop, 0 ≤ r X) (h₀ : ¬ Tendsto r atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, A ≤ r X := by
  have he : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ X : ℕ in atTop, ε ≤ r X := by
    by_contra! hu
    exact h₀ (tendsto_order.mpr ⟨fun _ h' => hr.mono fun _ h₁ => h'.trans_le h₁,hu⟩)
  obtain ⟨ε,hε,he⟩ := he
  have hp := mul_pos ha hε
  have hd : Disjoint (Set.Iic (a*ε/2)) (Set.Ici (a*ε)) :=
    Set.disjoint_left.mpr fun _ hx hy => (half_lt_self hp).not_ge (hy.trans hx)
  obtain ⟨f,hf,hg,hu⟩ := exists_continuous_zero_one_of_isClosed isClosed_Iic isClosed_Ici hd
  refine ⟨a*ε/2/b,by positivity,?_⟩
  by_contra! hh
  apply h f f.continuous hu
  · exact hh.mono fun X hx x hh' => hf (hh'.2.trans ((lt_div_iff₀' hb).mp hx).le)
  exact he.mono fun X hx x hh' => hg ((mul_le_mul_of_nonneg_left hx ha.le).trans hh'.1)

/-- For a sliding sample the only possible convergent scaling collapses
gaps to zero. The divisor need only be eventually positive. -/
theorem Concentrated.vanishing (h : Concentrated s θ) (hs : Sliding s) (h₀ : 0 < θ)
    (h₁ : θ < 1) (hw : ∀ᶠ X : ℕ in atTop, 0 < w X) (hl : Converges s w) :
    Tendsto (fun X : ℕ => (X:ℝ)^θ / w X) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,hh⟩ := h.band_bound h₀ h₁ (power_scale θ)
  have hi := inseparable hl hw hh
  have hn : ∀ᶠ X : ℕ in atTop, 0 ≤ (X:ℝ)^θ / w X :=
    hw.mono fun _ hp => div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hp.le
  have hab : a ≤ b := by
    obtain ⟨X,hp,hr⟩ := hh.exists
    obtain ⟨i,hi⟩ := card_pos.mp
      (show 0 < (band (s X) ((X:ℝ)^θ) a b).card by omega)
    exact (mem_filter.mp hi).2.1.trans (mem_filter.mp hi).2.2
  by_contra he
  obtain ⟨A,hA,hₐ⟩ := hi.away ha hb hn he
  obtain ⟨B,hB,hᵦ⟩ := hi.bounded ha hn hab
  have ht : ComparableScale w θ := by
    refine ⟨B⁻¹,A⁻¹,by positivity,by positivity,?_⟩
    filter_upwards [hw,hₐ,hᵦ] with X hx hy hz
    rw [inv_mul_le_iff₀ hB,le_inv_mul_iff₀ hA]
    exact ⟨(div_le_iff₀ hx).mp hz,(le_div_iff₀ hx).mp hy⟩
  obtain ⟨f,hf,hu,hc⟩ := h.no_limit_scaled hs h₀ h₁ ht
  obtain ⟨c,ht⟩ := hl f hf hu
  exact hc c ht

end NumberTheory.Distribution.DyadicGaps
