module

public import ArithmeticDerivative.RationalFibers.LargeTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moving ranks among rational derivative fibers

Ranks start at one. Equal counts occupy a consecutive set of ranks,
and any target in a tie is eligible at each of those ranks.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers
open Finset Filter Topology NumberTheory.RationalHeight NumberTheory.Counting.SelfPowers
open scoped Classical

variable {t : ℚ} {N a k r A : ℕ} {x : ℝ} {R : ℕ → ℕ} {T : ℕ → ℚ}

/-- Rank r in the list of all attained targets at height N, ordered
by decreasing fiber size and with ties broken arbitrarily. -/
def Ranked (N r : ℕ) (t : ℚ) : Prop :=
  let S := (ball N).image Dq
  t ∈ S ∧ (S.filter fun y => (fiber t N).card < (fiber y N).card).card < r ∧
    r ≤ (S.filter fun y => (fiber t N).card ≤ (fiber y N).card).card

theorem ranked_exists (hr : 0 < r) (hl : r ≤ ((ball N).image Dq).card) :
    ∃ t, Ranked N r t := by
  let S := (ball N).image Dq
  let f := fun t => (fiber t N).card
  let B := S.filter fun t => r ≤ (S.filter fun y => f t ≤ f y).card
  obtain ⟨z,hz,hm⟩ := S.exists_min_image f (card_pos.mp (hr.trans_le hl))
  have hb : z ∈ B := mem_filter.mpr ⟨hz,hl.trans (card_le_card (fun i h =>
    mem_filter.mpr ⟨h,hm i h⟩))⟩
  obtain ⟨t,ht,hg⟩ := B.exists_max_image f ⟨z,hb⟩
  refine ⟨t,(mem_filter.mp ht).1,?_,(mem_filter.mp ht).2⟩
  by_contra! h
  let D := S.filter fun i => f t < f i
  have hd : r ≤ D.card := h
  obtain ⟨i,hi,he⟩ := D.exists_min_image f (card_pos.mp (hr.trans_le hd))
  have hi' : i ∈ B := mem_filter.mpr ⟨(mem_filter.mp hi).1,
    hd.trans (card_le_card (fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,he j hj⟩))⟩
  exact (mem_filter.mp hi).2.not_ge (hg i hi')

theorem Ranked.at_least (ht : Ranked N r t) (A : ℕ) :
    (primes A N).card ≤ (fiber t N).card ↔ r ≤ (largeTargets A N).card := by
  constructor
  · intro h
    exact ht.2.2.trans (card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,h.trans (mem_filter.mp hi).2⟩))
  intro h
  by_contra! he
  exact ht.2.1.not_ge (h.trans (card_le_card (fun y hy => mem_filter.mpr
    ⟨(mem_filter.mp hy).1,he.trans_le (mem_filter.mp hy).2⟩)))

/-- A complete finite description of the ranks in a fixed tier, valid
at every sufficiently large height. -/
theorem ranked_iff (ha : 1 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ∀ t, Ranked N r t →
      (t ∈ stratum a N ↔ (largeTargets (a-1) N).card < r ∧ r ≤ (largeTargets a N).card) := by
  filter_upwards [cutoff_iff (by omega : 0 < a-1),cutoff_iff (by omega : 0 < a),
    eventually_ge_atTop a] with N h₁ h₂ hN r t ht
  rw [mem_stratum hN,← not_le,← ht.at_least,← ht.at_least,h₁,h₂]
  constructor
  · rintro ⟨hu,hd,he⟩
    exact ⟨fun h => by have := h.2.2; omega,hu,hd,he.le⟩
  rintro ⟨hl,hu,hd,hb⟩
  exact ⟨hu,hd,le_antisymm hb (le_of_not_gt fun h => hl ⟨hu,hd,by omega⟩)⟩

theorem rank_band (ha : 1 < a)
    (hb : ∀ᶠ N : ℕ in atTop, (largeTargets (a-1) N).card < R N ∧
      R N ≤ (largeTargets a N).card) :
    ∀ᶠ N in atTop, (∃ t, Ranked N (R N) t) ∧ ∀ t, Ranked N (R N) t → t ∈ stratum a N := by
  filter_upwards [ranked_iff ha,hb] with N h hN
  exact ⟨ranked_exists (Nat.zero_lt_of_lt hN.1)
    (hN.2.trans (card_le_card (filter_subset ..))), fun t ht => (h _ _ ht).mpr hN⟩


private theorem lt_of_scale {U V : ℕ → ℕ} {x y : ℝ}
    (hU : Tendsto (fun N => (U N : ℝ) / size N^k) atTop (𝓝 x))
    (hV : Tendsto (fun N => (V N : ℝ) / size N^k) atTop (𝓝 y)) (h : x < y) :
    ∀ᶠ N : ℕ in atTop, U N < V N := by
  filter_upwards [hU.eventually_lt hV h,size_top.eventually (eventually_gt_atTop 0)] with N he hp
  exact_mod_cast (div_lt_div_iff_of_pos_right (pow_pos hp k)).mp he

private theorem four_lt (k : ℕ) : 4^k < 4^(k+1) :=
  Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.lt_succ_self k)

private theorem upper_band
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, R N < (largeTargets (4^(k+1)) N).card := by
  have h : Tendsto (fun N => (R N:ℝ) / size N^(k+1)) atTop (𝓝 0) := by
    simpa only [div_div,← pow_succ] using hr.div_atTop size_top
  exact lt_of_scale h (large_targets_limit le_rfl (four_lt (k+1))) (by positivity)

/-- Below the transition at scale k, every such rank is eventually in
the group with numerator 4^k, including both choices of sign. -/
theorem rank_below (hk : 0 < k) (hx : 0 < x) (hx' : x < 2/(k.factorial:ℝ)^2)
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, (∃ t, Ranked N (R N) t) ∧
      ∀ t, Ranked N (R N) t → t ∈ stratum (4^k) N := by
  apply rank_band (Nat.one_lt_pow hk.ne' (by decide))
  filter_upwards [lt_of_scale (below_power_limit hk) hr hx,
    lt_of_scale hr (large_targets_limit le_rfl (four_lt k)) hx'] with N hl hu
  exact ⟨hl,hu.le⟩

/-- Above the transition the numerator jumps directly to 4^(k+1).
The groups in between are smaller by at least one power of the scale. -/
theorem rank_above (hx : 2/(k.factorial:ℝ)^2 < x)
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, (∃ t, Ranked N (R N) t) ∧
      ∀ t, Ranked N (R N) t → t ∈ stratum (4^(k+1)) N := by
  apply rank_band (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))
  have h := large_targets_limit (Nat.le_sub_one_of_lt (four_lt k))
    (Nat.sub_lt (by positivity) one_pos)
  filter_upwards [lt_of_scale h hr hx,upper_band hr] with N hl hu
  exact ⟨hl,hu.le⟩

/-- The normalized count at any moving rank away from a transition. -/
theorem rank_limit (hk : 0 < k) (hx : 0 < x) (hx' : x ≠ 2/(k.factorial:ℝ)^2)
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 x))
    (ht : ∀ᶠ N in atTop, Ranked N (R N) (T N)) :
    Tendsto (fun N => (fiber (T N) N).card * (Real.log N / (N:ℝ))) atTop
      (𝓝 (if x < 2/(k.factorial:ℝ)^2 then 1/(4:ℝ)^k else 1/(4:ℝ)^(k+1))) := by
  rcases hx'.lt_or_gt with hl|hg
  · rw [ite_eq_left hl]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using stratum_limit
      (((rank_below hk hx hl hr).and ht).mono fun _ h => h.1.2 _ h.2)
  rw [ite_eq_right hg.not_gt]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using stratum_limit
    (((rank_above hg hr).and ht).mono fun _ h => h.1.2 _ h.2)


/-- At any positive finite multiple of the kth scale, every rank is
attained, and its target has an active numerator in the indicated band. -/
theorem rank_range (hk : 0 < k) (hx : 0 < x)
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 x)) :
    ∀ᶠ N in atTop, (∃ t, Ranked N (R N) t) ∧ ∀ t, Ranked N (R N) t →
      ∃ a ∈ Icc (4^k) (4^(k+1)), a ∣ D a ∧ t ∈ stratum a N := by
  have hl : 1 < 4^k := Nat.one_lt_pow hk.ne' (by decide)
  filter_upwards [lt_of_scale (below_power_limit hk) hr hx,upper_band hr,
    cutoff_iff (by omega : 0 < 4^k-1),cutoff_iff (by positivity : 0 < 4^(k+1)),
    eventually_ge_atTop (4^(k+1))] with N h₁ h₂ h₃ h₄ h₅
  refine ⟨ranked_exists (Nat.zero_lt_of_lt h₁) (h₂.le.trans (card_le_card (filter_subset ..))),
    fun t ht => ?_⟩
  obtain ⟨hu,hd,hb⟩ := (h₄ t).mp ((ht.at_least _).mpr h₂.le)
  have h : 4^k ≤ t.num.natAbs := by
    exact le_of_not_gt fun he => h₁.not_ge ((ht.at_least _).mp
      ((h₃ t).mpr ⟨hu,hd,Nat.le_sub_one_of_lt he⟩))
  exact ⟨_,mem_Icc.mpr ⟨h,hb⟩,hu.numerator.2,(mem_stratum (hb.trans h₅)).mpr ⟨hu,hd,rfl⟩⟩

end ArithmeticDerivative.RationalFibers
