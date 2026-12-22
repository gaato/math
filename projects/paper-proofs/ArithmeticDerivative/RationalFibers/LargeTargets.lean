module

public import ArithmeticDerivative.RationalFibers.GroupSize
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# How many rational fibers exceed a fixed prime-count threshold?

Among all products of k prime self-powers, the smallest is 4^k.
Replacing a single four by the next factor, 27, already exceeds
4^(k+1). This makes 4^k the only numerator contributing to the
leading term between two successive powers of four.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers

open Finset Filter Topology UnitPreimages NumberTheory.RationalHeight
open NumberTheory.Counting.SelfPowers
open scoped Classical

variable {a k N A : ℕ} {t : ℚ}

theorem power_four (k : ℕ) : D (4^k) = 4^k*k := by
  apply (selfPowers_iff (d := 4^k) (k := k)).mp _ |>.2
  refine ⟨List.replicate k 2,by simp,?_,?_⟩
  · intro p hp
    rw [(List.mem_replicate.mp hp).2]
    exact Nat.prime_two
  simp

private theorem least_product (xs : List ℕ) (hp : ∀ p ∈ xs, p.Prime) :
    (xs.map fun p => p^p).prod = 4^xs.length ∨
    4^(xs.length+1) ≤ (xs.map fun p => p^p).prod := by
  induction xs with
  | nil => exact .inl rfl
  | cons p xs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp hp
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    by_cases h₂ : p = 2
    · subst p
      rw [pow_succ' 4 xs.length,pow_succ' 4 (xs.length+1)]
      exact (ih hs).imp (fun he => congrArg (4*·) he)
        (fun hl => Nat.mul_le_mul_left 4 hl)
    have h₃ : 3 ≤ p := by have := h.two_le; omega
    have hm : 4*4 ≤ p^p := le_trans (by decide : 4*4 ≤ 3^3)
      ((Nat.pow_le_pow_left h₃ 3).trans (Nat.pow_le_pow_right h.pos h₃))
    have hl : 4^xs.length ≤ (xs.map fun p => p^p).prod :=
      (ih hs).elim (fun he => he.ge)
        (fun he => (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ _)).trans he)
    right
    rw [pow_succ',pow_succ',← mul_assoc]
    exact Nat.mul_le_mul hm hl

theorem numerator_gap (ha : 0 < a) (hd : D a = a*k) :
    a = 4^k ∨ 4^(k+1) ≤ a := by
  obtain ⟨xs,rfl,hp,rfl⟩ := selfPowers_iff.mpr ⟨ha,hd⟩
  exact least_product xs hp

private theorem other_stratum (ha : 0 < a) (hl : a < 4^(k+1)) (hne : a ≠ 4^k) :
    Tendsto (fun N => ((stratum a N).card:ℝ) / size N^k) atTop (𝓝 0) := by
  by_cases hd : a ∣ D a
  · obtain ⟨j,hj⟩ := hd
    have hlt : j < k := by
      rcases numerator_gap ha hj with he|he
      · have hl' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (he ▸ hl : 4^j < 4^(k+1))
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hl') (fun e => hne (by rwa [← e]))
      have hl' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (he.trans_lt hl)
      omega
    have hv := (stratum_size ha hj).div_atTop
      ((tendsto_pow_atTop (Nat.sub_pos_of_lt hlt).ne').comp size_top)
    simpa only [Function.comp_def,div_div,← pow_add,Nat.add_sub_of_le hlt.le] using hv
  have hh (N : ℕ) : stratum a N = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    have ht' := mem_filter.mp ht
    exact hd (ht'.2.2 ▸ ht'.2.1.numerator.2)
  simp [hh]

/-- The targets attained in the height ball that have at least
π(N/A) preimages there. -/
def largeTargets (A N : ℕ) :=
  ((ball N).image Dq).filter fun t => (primes A N).card ≤ (fiber t N).card

theorem large_targets_eq (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, largeTargets A N =
      ((ball N).filter Active).filter fun t => t.num.natAbs ∈ Ioc 0 A := by
  filter_upwards [cutoff_iff hA,eventually_ge_atTop (A*2)] with N h hN
  ext t
  simp only [largeTargets,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨_,ht⟩
    obtain ⟨hv,hd,hu⟩ := (h t).mp ht
    exact ⟨⟨mem_ball.mpr (max_le (hu.trans (by omega)) hd),hv⟩,hv.numerator.1,hu⟩
  rintro ⟨⟨hb,hv⟩,_,hu⟩
  have hd : t.den ≤ N := (le_max_right _ _).trans (mem_ball.mp hb)
  have hf := (h t).mpr ⟨hv,hd,hu⟩
  have hp := card_pos.mpr ⟨2,(mem_primes hA).mpr ⟨Nat.prime_two,hN⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hp.trans_le hf)
  exact ⟨mem_image.mpr ⟨x,mem_ball.mpr (mem_fiber.mp hx).1,(mem_fiber.mp hx).2⟩,hf⟩

theorem large_targets_card (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (largeTargets A N).card = ∑ a ∈ Ioc 0 A, (stratum a N).card := by
  filter_upwards [large_targets_eq hA] with N h
  rw [h,← sum_card_fiberwise_eq_card_filter]
  simp only [filter_filter,stratum]


/-- Leading term of the number of fibers of size at least π(N/A).
The exponent and constant change exactly at the powers of four. -/
theorem large_targets_limit (h₀ : 4^k ≤ A) (h₁ : A < 4^(k+1)) :
    Tendsto (fun N => ((largeTargets A N).card:ℝ) / size N^k)
      atTop (𝓝 (2 / (k.factorial:ℝ)^2)) := by
  let c (a : ℕ) : ℝ := if a = 4^k then 2 / (k.factorial:ℝ)^2 else 0
  have hp : 0 < 4^k := by positivity
  have hh (a : ℕ) (ha : a ∈ Ioc 0 A) :
      Tendsto (fun N => ((stratum a N).card:ℝ) / size N^k) atTop (𝓝 (c a)) := by
    by_cases he : a = 4^k
    · subst a
      simpa only [c,ite_true] using stratum_size hp (power_four k)
    simp only [c,he,ite_false]
    exact other_stratum (mem_Ioc.mp ha).1 ((mem_Ioc.mp ha).2.trans_lt h₁) he
  have h := tendsto_finsetSum (Ioc 0 A) hh
  have he : ∑ a ∈ Ioc 0 A, c a = 2 / (k.factorial:ℝ)^2 := by
    simp [c,mem_Ioc,hp,h₀]
  rw [he] at h
  apply h.congr'
  filter_upwards [large_targets_card (hp.trans_le h₀)] with N hN
  rw [hN,Nat.cast_sum,sum_div]

theorem below_power_limit (hk : 0 < k) :
    Tendsto (fun N => ((largeTargets (4^k-1) N).card:ℝ) / size N^k) atTop (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := large_targets_limit (k := k) (A := 4^(k+1)-1)
    (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.lt_succ_self k)))
    (Nat.sub_lt (by positivity) one_pos)
  simpa only [div_div,← pow_succ] using h.div_atTop size_top

end ArithmeticDerivative.RationalFibers
