module

public import ArithmeticDerivative.RationalFibers.Coefficients

/-!
# The largest rational fibers, uniformly over the target
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory.RationalHeight
open NumberTheory

noncomputable section
open Finset Filter Real Topology Rankin
open scoped Classical

variable {t : ℚ} {a N : ℕ}

theorem card_neg (t : ℚ) (N : ℕ) : (fiber (-t) N).card = (fiber t N).card := by
  refine card_nbij' Neg.neg Neg.neg ?_ ?_ (fun x _ => neg_neg x) (fun x _ => neg_neg x)
  · intro x hx
    obtain ⟨h,he⟩ := mem_fiber.mp hx
    exact mem_fiber.mpr ⟨by rwa [height_neg],by rw [Dq_neg,he,neg_neg]⟩
  intro x hx
  obtain ⟨h,he⟩ := mem_fiber.mp hx
  exact mem_fiber.mpr ⟨by rwa [height_neg],by rw [Dq_neg,he]⟩

/-- All targets below a specified threshold for the coefficient
have the same asymptotic upper bound, uniformly. -/
def upper (a N : ℕ) := N * exp (-rootLog N) + (primes a N).card

theorem upper_bound (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, (Active t → a ≤ t.num.natAbs) →
      ((fiber t N).card:ℝ) ≤ upper a N := by
  filter_upwards [uniform_remainder (by norm_num : (0:ℝ) < 1)] with N h t ht
  rw [split_count,Nat.cast_add,upper]
  refine add_le_add (by simpa using h t) ?_
  split
  · rename_i hh
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    have hl := ht hh.1
    obtain ⟨hp,hu⟩ := (mem_primes (ha.trans_le hl)).mp hp
    exact (mem_primes ha).mpr ⟨hp,(Nat.mul_le_mul_right _ hl).trans hu⟩
  simp

theorem upper_limit (a : ℕ) :
    Tendsto (fun N : ℕ => upper a N * (log N / (N:ℝ))) atTop (𝓝 (1/(a:ℝ))) := by
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp rootLog_top).add (primes_limit a)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Function.comp_apply,rootLog_sq,upper,add_mul]
  field_simp

theorem Active.dominates (h : Active t) (ha : t.num.natAbs < a) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℚ, (Active y → a ≤ y.num.natAbs) →
      (fiber y N).card < (fiber t N).card := by
  have hlt : 1 / (a:ℝ) < coefficient t := by
    rw [coefficient,ite_eq_left h]
    exact one_div_lt_one_div_of_lt (by exact_mod_cast h.numerator.1) (by exact_mod_cast ha)
  filter_upwards [upper_bound (h.numerator.1.trans ha),
    (upper_limit a).eventually_lt (fiber_limit t) hlt] with N hu hv y hy
  have hh := (mul_le_mul_of_nonneg_right (hu y hy)
    (div_nonneg (log_natCast_nonneg N) (Nat.cast_nonneg N))).trans_lt hv
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hh
    (div_nonneg (log_natCast_nonneg N) (Nat.cast_nonneg N)))

/-- The two signs of one are the only maximizing targets for all
sufficiently large height cutoffs. -/
theorem largest :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, (fiber 1 N).card ≤ (fiber t N).card ↔ t = 1 ∨ t = -1 := by
  have h : Active 1 := ⟨one_ne_zero,Dq_one⟩
  filter_upwards [h.dominates (a := 4) (by decide)] with N hN t
  refine ⟨fun he => ?_,?_⟩
  · by_contra! hn
    exact (hN t (fun h => h.nonunit hn.1 hn.2)).not_ge he
  rintro (rfl|rfl)
  · exact le_rfl
  rw [card_neg]

/-- Remove both signs of the first place before taking a maximum. -/
def otherTargets (N : ℕ) := ((ball N).image Dq).filter (fun t => t ≠ 1 ∧ t ≠ -1)

def second (N : ℕ) := (otherTargets N).sup fun t => (fiber t N).card

theorem le_second (hp : t ≠ 1) (hm : t ≠ -1) (N : ℕ) : (fiber t N).card ≤ second N := by
  by_cases h : (fiber t N).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hl,hv⟩ := mem_fiber.mp hx
    exact le_sup (s := otherTargets N) (f := fun y => (fiber y N).card)
      (b := t) (mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_ball.mpr hl,hv⟩,hp,hm⟩)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem second_attained (hN : 0 < N) :
    ∃ t : ℚ, t ≠ 1 ∧ t ≠ -1 ∧ second N = (fiber t N).card := by
  have he : (otherTargets N).Nonempty := by
    exact ⟨0,mem_filter.mpr ⟨mem_image.mpr ⟨0,mem_ball.mpr (by simp [height]; omega),Dq_zero⟩,
      by norm_num⟩⟩
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup _ he (fun y => (fiber y N).card)
  exact ⟨t,(mem_filter.mp ht).2.1,(mem_filter.mp ht).2.2,he⟩

theorem active_four : Active (4/27) := by
  exact ⟨by norm_num,by decide +kernel⟩

theorem second_limit :
    Tendsto (fun N : ℕ => (second N:ℝ) * (log N / (N:ℝ))) atTop (𝓝 (1/4)) := by
  have h := fiber_limit (4/27)
  rw [coefficient,ite_eq_left active_four,show (4/27:ℚ).num.natAbs = 4 by decide +kernel,Nat.cast_ofNat] at h
  have hu := upper_limit 4
  rw [Nat.cast_ofNat] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  · exact .of_forall fun N => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (le_second (by norm_num) (by norm_num) N))
      (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  filter_upwards [eventually_gt_atTop 0,upper_bound (by decide : 0 < 4)] with N hn hN
  obtain ⟨t,hp,hm,he⟩ := second_attained hn
  rw [he]
  exact mul_le_mul_of_nonneg_right (hN t (fun h => h.nonunit hp hm))
    (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))

/-- Necessary for second place. The exact maximizer within this family
may depend on the height cutoff. -/
theorem second_shape :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, t ≠ 1 → t ≠ -1 → second N = (fiber t N).card →
      t.num.natAbs = 4 ∧ ∃ p : ℕ, p.Prime ∧ t.den = p^p := by
  filter_upwards [active_four.dominates (a := 5) (by decide +kernel)] with N h t hp hm he
  have hlo := le_second (t := 4/27) (by norm_num) (by norm_num) N
  rw [he] at hlo
  have hlt : ¬ (Active t → 5 ≤ t.num.natAbs) := fun ht => (h t ht).not_ge hlo
  push Not at hlt
  have := hlt.1.nonunit hp hm
  have hn : t.num.natAbs = 4 := by omega
  exact ⟨hn,(four_iff hn).mp hlt.1⟩

end

end ArithmeticDerivative.RationalFibers
