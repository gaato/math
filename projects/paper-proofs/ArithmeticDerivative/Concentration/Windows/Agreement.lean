module

public import ArithmeticDerivative.Concentration.Phase.Layer
public import NumberTheory.Distribution.Moving.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agreement of the actual and truncated tests

Agreement of the two counts alone cannot control consecutive gaps.
Counting also the points below the smaller of the two thresholds
bounds the number of disagreements.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

private theorem disagreement {P Q R : Prop} (h : R → P ∧ Q) :
    |bit P - bit Q| ≤ bit P + bit Q - 2*bit R := by
  by_cases hr : R
  · simp [hr,(h hr).1,(h hr).2]
    norm_num
  rw [bit_no hr,mul_zero,sub_zero]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (bit_nonneg _),abs_of_nonneg (bit_nonneg _)])

variable {a t ε : ℝ} {m : ℕ}

/-- In a layer only the odd cofactors are sampled. Their approximation
uses the actual power of two in the argument of the residue table. -/
theorem odd_agreement (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    (∑ u ∈ Ioc 0 (cut m a k t) with ¬2 ∣ u,
      |bit (success m K a (2^k*u)) -
        bit ((u:ℝ) ≤ exp (residueScore a R (2^k*u % period R))*scale m a k)|) ≤
      ε*scale m a k := by
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [level_tail m ha ht (show 0 < η/(4*t)*(η/4) by positivity)] with R hR
  have hb := period_pos R
  have ho := period_odd R
  have htail := (tendsto_const_nhds (x := 2*(period R:ℝ))).div_atTop (scale_top m ha)
  filter_upwards [hR,layer_test hm K ha,eventually_gt_atTop 0,
    htail.eventually (gt_mem_nhds (show 0 < η/4 by positivity))] with k hk hu hk₀ hle
  let s := scale m a k
  let b := period R
  let f := residueScore a R
  let P (u : ℕ) := success m K a (2^k*u)
  let Q (u : ℕ) := (u:ℝ) ≤ exp (f (2^k*u % b))*s
  let z (u : ℕ) := min (level m a k u) (approx a R k u)
  let J (u : ℕ) := (u:ℝ) < exp (z u)*s
  let S := Ioc 0 (cut m a k t)
  have hs : 0 < s := scale_pos ..
  have hw (u : ℕ) (h : ¬2 ∣ u) : approx a R k u = f (2^k*u % b) := approx_eq a R hk₀ h
  have hj : (∑ u ∈ S, |z u - approx a R k u|) ≤ η/(4*t)*(η/4)*s := by
    refine le_trans (sum_le_sum fun u _ => ?_) hk
    unfold z
    rcases le_total (level m a k u) (approx a R k u) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,sub_self,abs_zero]
    exact abs_nonneg _
  have hp := score_average (P := P) hb ho (ho.pow_right k) hs ht hη hu hw hk hle
  have hq := sample_error hb ho (ho.pow_right k) hs ht f
  have hJ := score_average (P := J) (z := z) hb ho (ho.pow_right k) hs ht hη
    (fun _ _ => Iff.rfl) hw hj hle
  have hd : (∑ u ∈ S with ¬2 ∣ u, |bit (P u) - bit (Q u)|) ≤
      (∑ u ∈ S, bit (¬2 ∣ u ∧ P u)) + (∑ u ∈ S, bit (¬2 ∣ u ∧ Q u)) -
      2*(∑ u ∈ S, bit (¬2 ∣ u ∧ J u)) := by
    rw [sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro u h
    by_cases h₀ : 2 ∣ u
    · simp [h₀]
    simp only [h₀,not_false_eq_true,true_and,ite_true]
    apply disagreement
    intro hj'
    have hl (y : ℝ) (hy : z u ≤ y) : (u:ℝ) < exp y*s :=
      lt_of_lt_of_le hj' (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) hs.le)
    refine ⟨(hu u (mem_Ioc.mp h).1).mpr (hl _ (min_le_left ..)),?_⟩
    unfold Q
    rw [← hw u h₀]
    exact (hl _ (min_le_right ..)).le
  apply hd.trans
  rw [← div_le_iff₀ hs,sub_div,add_div, mul_div_assoc]
  change |(∑ u ∈ S, bit (¬2 ∣ u ∧ P u))/s - _| < η at hp
  change |(∑ u ∈ S, bit (¬2 ∣ u ∧ J u))/s - _| < η at hJ
  change |(∑ u ∈ S, bit (¬2 ∣ u ∧ Q u))/s - _| ≤ _ at hq
  change 2*(period R:ℝ)/s < η/4 at hle
  linarith only [(abs_lt.mp hp).2,(abs_lt.mp hJ).1,(abs_le.mp hq).2,hle,he,
    show η = ε/4 from rfl]

/-- The odd residues of the grid step stabilize separately at every modulus. -/
def StablePowers (k : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → b.Coprime 2 → ∃ r, ∀ᶠ n in atTop, 2^(k n) ≡ r [MOD b]

variable {k : ℕ → ℕ}

theorem StablePowers.succ (h : StablePowers k) : StablePowers (fun n => k n+1) := by
  intro b hb ho
  obtain ⟨r,hr⟩ := h b hb ho
  refine ⟨r*2,hr.mono fun n hn => ?_⟩
  rw [pow_succ]
  exact hn.mul_right 2

theorem StablePowers.sub (h : StablePowers k) (hk : Tendsto k atTop atTop) (j : ℕ) :
    StablePowers (fun n => k n-j) := by
  intro b hb ho
  obtain ⟨r,hr⟩ := h b hb ho
  have he := hr.and (hk.eventually (eventually_ge_atTop j))
  obtain ⟨l,hl,hjl⟩ := he.exists
  refine ⟨2^(k l-j),he.mono fun n hn => ?_⟩
  apply Nat.ModEq.cancel_left_of_coprime (ho.pow_right j)
  rw [← pow_add,← pow_add,Nat.add_sub_of_le hn.2,Nat.add_sub_of_le hjl]
  exact hn.1.trans hl.symm

theorem odd_table (hm : 0 < m) (K : ℕ) (ha : topRate < a) (hk : Tendsto k atTop atTop)
    (h : StablePowers k) (ht : 0 < t) (he : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ ∃ w : ℕ → ℝ, (∀ r, 0 ≤ w r) ∧
      (∀ i j, i ≡ j [MOD b] → w i = w j) ∧
      ∀ᶠ n in atTop, (∑ u ∈ Ioc 0 (cut m a (k n) t) with ¬2 ∣ u,
        |bit (success m K a (2^(k n)*u)) - bit ((u:ℝ) ≤ w u * scale m a (k n))|) ≤
        ε * scale m a (k n) := by
  obtain ⟨R,hR⟩ := (odd_agreement hm K ha ht he).exists
  obtain ⟨r,hr⟩ := h _ (period_pos R) (period_odd R)
  refine ⟨_,period_pos R,fun i => exp (residueScore a R (r*i % period R)),
    fun _ => (exp_pos _).le,fun i j hij => ?_,?_⟩
  · simp only [show r*i % period R = r*j % period R from hij.mul_left r]
  filter_upwards [hr,hk.eventually hR] with n hn h'
  have hu (u : ℕ) : 2^(k n)*u % period R = r*u % period R := hn.mul_right u
  simp only [hu] at h'
  exact h'

end ArithmeticDerivative.Collision.Ordinary.Phase
