module

public import ArithmeticDerivative.RationalFibers.Ranks
import Mathlib.Tactic.Positivity

/-!
# All limits at a change of rank scale

At the critical multiple of the kth scale the limit depends on lower
order terms in the rank. Taking the last rank of a group, or the first
rank of the next large group, realizes each possible limit.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers
open Finset Filter Topology NumberTheory.Counting.SelfPowers
open scoped Classical

variable {a k : ℕ} {x y : ℝ} {R : ℕ → ℕ} {T : ℕ → ℚ}

/-- A limiting normalized fiber count at the critical rank scale. -/
def CriticalLimit (k : ℕ) (y : ℝ) : Prop :=
  ∃ (R : ℕ → ℕ) (T : ℕ → ℚ),
    Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 (2/(k.factorial:ℝ)^2)) ∧
    (∀ᶠ N in atTop, Ranked N (R N) (T N)) ∧
    Tendsto (fun N => (fiber (T N) N).card * (Real.log N / (N:ℝ))) atTop (𝓝 y)

private theorem large_targets_step (ha : 1 < a) (hd : a ∣ D a) :
    ∀ᶠ N : ℕ in atTop, (largeTargets (a-1) N).card < (largeTargets a N).card := by
  filter_upwards [large_targets_eq (by omega : 0 < a-1),large_targets_eq (by omega : 0 < a),
    (stratum_grows ha hd).eventually (eventually_gt_atTop 0)] with N h₁ h₂ h₃
  obtain ⟨t,ht⟩ := card_pos.mp h₃
  obtain ⟨hb,hv,hn⟩ := mem_filter.mp ht
  rw [h₁,h₂]
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,Ioc_subset_Ioc_right (Nat.sub_le a 1) hh⟩
  intro h
  have he := h (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hv⟩,
    mem_Ioc.mpr ⟨hv.numerator.1,hn.le⟩⟩)
  have := (mem_Ioc.mp (mem_filter.mp he).2).2
  omega

private theorem critical_of_rank (ha : 1 < a)
    (hr : Tendsto (fun N => (R N:ℝ) / size N^k) atTop (𝓝 (2/(k.factorial:ℝ)^2)))
    (hb : ∀ᶠ N : ℕ in atTop, (largeTargets (a-1) N).card < R N ∧
      R N ≤ (largeTargets a N).card) :
    CriticalLimit k (1/(a:ℝ)) := by
  have h := rank_band ha hb
  let T (N : ℕ) := if he : ∃ t, Ranked N (R N) t then he.choose else 0
  have ht : ∀ᶠ N in atTop, Ranked N (R N) (T N) := by
    filter_upwards [h] with N hN
    simpa only [T,dite_eq_left hN.1] using hN.1.choose_spec
  exact ⟨R,T,hr,ht,stratum_limit ((h.and ht).mono fun _ hn => hn.1.2 _ hn.2)⟩

theorem critical_realize (hk : 0 < k) (hl : 4^k ≤ a) (hu : a ≤ 4^(k+1)) (hd : a ∣ D a) :
    CriticalLimit k (1/(a:ℝ)) := by
  have ha := (Nat.one_lt_pow hk.ne' (by decide : 1 < 4)).trans_le hl
  have hs := large_targets_step ha hd
  rcases hu.lt_or_eq with h|rfl
  · exact critical_of_rank (R := fun N => (largeTargets a N).card) ha
      (large_targets_limit hl h) (hs.mono fun _ hv => ⟨hv,le_rfl⟩)
  have hm := large_targets_limit (Nat.le_sub_one_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.lt_succ_self k))) (Nat.sub_lt ha.bot_lt one_pos)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_pow_atTop hk.ne').comp size_top)
  refine critical_of_rank (R := fun N => (largeTargets (4^(k+1)-1) N).card+1) ha ?_
    (hs.mono fun _ hv => ⟨Nat.lt_succ_self _,hv⟩)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,Function.comp_def,add_zero] using hm.add h₁


theorem critical_limit_iff (hk : 0 < k) :
    CriticalLimit k y ↔ ∃ a ∈ Icc (4^k) (4^(k+1)), a ∣ D a ∧ y = 1/(a:ℝ) := by
  constructor
  · rintro ⟨R,T,hr,ht,hy⟩
    have he : ∃ᶠ N in atTop, ∃ a : ↥(Icc (4^k) (4^(k+1))),
        a.val ∣ D a.val ∧ T N ∈ stratum a.val N := by
      apply Eventually.frequently
      filter_upwards [rank_range hk (by positivity) hr,ht] with N h hN
      obtain ⟨a,ha,h₁,h₂⟩ := h.2 _ hN
      exact ⟨⟨a,ha⟩,h₁,h₂⟩
    obtain ⟨a,ha⟩ := frequently_exists.mp he
    have h := (remainder_limit T 1).add (primes_limit a.val)
    rw [zero_add] at h
    refine ⟨a.val,a.property,ha.exists.choose_spec.1,
      tendsto_nhds_unique_of_frequently_eq hy h ?_⟩
    exact ha.mono fun N hN => by simp [stratum_count hN.2,add_mul]
  rintro ⟨a,ha,hd,rfl⟩
  exact critical_realize hk (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 hd

end ArithmeticDerivative.RationalFibers
