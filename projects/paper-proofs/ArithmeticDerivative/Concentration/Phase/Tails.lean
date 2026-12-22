module

public import ArithmeticDerivative.Concentration.Phase.Bands
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of two-adic valuations outside the window
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K n k l : ℕ} {a t η ε : ℝ}

def beta (a : ℝ) := 1 - topRate / a

theorem beta_pos (ha : topRate < a) : 0 < beta a :=
  sub_pos.mpr ((div_lt_one (topRate_pos.trans ha)).mpr ha)

theorem beta_lt (ha : topRate < a) : beta a < 1 :=
  sub_lt_self _ (div_pos topRate_pos (topRate_pos.trans ha))

theorem base_gt (ha : topRate < a) : 1 < base a := by
  unfold base
  linarith only [step_gt ha]

theorem base_theta (ha : topRate < a) : base a ^ (topRate/a) = 2 := by
  have ht := topRate_pos
  have hp := step_pos a
  have h₀ := ht.trans ha
  rw [rpow_def_of_pos (base_pos a),base,log_mul (by norm_num) hp.ne',step,log_exp]
  conv_rhs => rw [← exp_log (by norm_num : (0:ℝ) < 2)]
  unfold gamma
  congr 1
  field_simp
  ring

theorem base_beta (ha : topRate < a) : base a ^ beta a = step a := by
  rw [beta,rpow_sub (base_pos a),rpow_one,base_theta ha,base]
  ring

theorem size_rpow (m : ℕ) (a : ℝ) (k : ℕ) (z : ℝ) :
    size m a k ^ z = unitScale m ^ z * (base a ^ z)^k := by
  rw [size_eq,mul_rpow (unit_pos m).le (pow_pos (base_pos a) _).le,
    ← rpow_natCast_mul (base_pos a).le,mul_comm (k:ℝ),rpow_mul_natCast (base_pos a).le]

theorem size_beta (m : ℕ) (ha : topRate < a) (k : ℕ) :
    size m a k ^ beta a * unitScale m ^ (topRate/a) = scale m a k := by
  rw [size_rpow,base_beta ha,mul_right_comm,← rpow_add (unit_pos m),
    beta,sub_add_cancel,rpow_one,scale]

theorem limitX_le (m k : ℕ) (a : ℝ) (ht : 0 < t) :
    (limitX m a k t:ℝ) ≤ t * size m a k := Nat.floor_le (mul_pos ht (size_pos ..)).le

theorem whole_small (m K : ℕ) (ha : topRate < a) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ k, whole m K a k η ≤ ε := by
  obtain ⟨C,hC,h⟩ := inverse_upper m K ha
  have hb := beta_pos ha
  have hp := unit_pos m
  let η := (ε * unitScale m ^ (topRate/a) / C) ^ (beta a)⁻¹
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun k => ?_⟩
  have hi := rpow_le_rpow (by positivity) (limitX_le m k a hη) hb.le
  rw [mul_rpow hη.le (size_pos ..).le,show η ^ beta a = _ from
    rpow_inv_rpow (by positivity : 0 ≤ ε * unitScale m ^ (topRate/a) / C) hb.ne'] at hi
  rw [whole,div_le_iff₀ (scale_pos ..)]
  refine (h _).trans ((mul_le_mul_of_nonneg_left hi hC.le).trans_eq ?_)
  rw [← size_beta m ha k]
  field_simp

def threshold (m : ℕ) (a η : ℝ) := (η * unitScale m) ^ (topRate/a) / exp 1

theorem late_weight (ha : topRate < a) (hη : 0 < η) (hn : 0 < n)
    (hx : limitX m a k η < n) (hs : success m K a n) :
    threshold m a η * 2^k ≤ slopeWeight n := by
  have h₀ := unit_pos m
  have hw : η * size m a k < n :=
    (Nat.floor_lt (mul_pos hη (size_pos ..)).le).mp hx
  have hi := rpow_le_rpow (mul_pos hη (size_pos ..)).le hw.le
    (div_pos topRate_pos (topRate_pos.trans ha)).le
  rw [mul_rpow hη.le (size_pos ..).le,size_rpow,base_theta ha,← mul_assoc,
    ← mul_rpow hη.le h₀.le] at hi
  unfold threshold
  rw [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  apply hi.trans
  rw [rpow_def_of_pos (by positivity),slopeWeight,← exp_add,exp_le_exp,mul_comm,
    ← slope_eq hn]
  exact Covers.inverse_slope hs ha.le

theorem low_bound (m K : ℕ) (ha : topRate < a) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ k ≥ l,
      low (indicator m K a) (limitX m a k t) (k-l) / scale m a k < ε := by
  obtain ⟨η,hη,hu⟩ := whole_small m K ha (half_pos he)
  obtain ⟨C,hC,h⟩ := low_moment
  let d := threshold m a η
  have hd : 0 < d := by
    have hp := unit_pos m
    unfold d threshold
    positivity
  have hl := (tendsto_const_nhds (x := C*t/d^2)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos he))] with l hl k hk
  let f := indicator m K a
  let X := limitX m a k t
  let Y := limitX m a k η
  let S := (Ioc 0 X).filter (fun n => ¬2^(k-l) ∣ n)
  let T := d * 2^k
  have hT : 0 < T := by unfold T; positivity
  have hs := scale_pos m a k
  have h₁ : (∑ n ∈ S with n ≤ Y, f n) ≤ inverseCount m K a Y := by
    change _ ≤ ∑ n ∈ Ioc 0 Y, f n
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => bit_nonneg (success m K a n))
    intro i hi
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1,
      (mem_filter.mp hi).2⟩
  have h₂ : (∑ n ∈ S with ¬n ≤ Y, f n) ≤ C*2^(k-l)*X / T^2 := by
    rw [le_div_iff₀ (by positivity),sum_mul]
    refine le_trans ?_ (h X (k-l))
    refine sum_le_sum_of_injOn id (fun _ _ _ _ he => he) (by simpa only [image_id] using filter_subset (fun n => ¬n ≤ Y) S)
      ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    change bit (success m K a i) * T^2 ≤ slopeWeight i ^ 2
    by_cases hp : success m K a i
    · rw [bit_yes hp,one_mul]
      exact pow_le_pow_left₀ hT.le (late_weight ha hη
        (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
        (lt_of_not_ge (mem_filter.mp hi).2) hp) 2
    rw [bit_no hp,zero_mul]
    exact sq_nonneg _
  have h₃ : C*2^(k-l)*X / T^2 / scale m a k ≤ C*t/d^2/2^l := by
    have hi := mul_le_mul_of_nonneg_left (limitX_le m k a ht)
      (by positivity : 0 ≤ C*2^(k-l))
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hi (sq_nonneg _)) hs.le).trans_eq ?_
    unfold T size
    rw [show (2:ℝ)^(k-l) = 2^k/2^l by rw [eq_div_iff (by positivity),← pow_add,
      Nat.sub_add_cancel hk]]
    field_simp
  change (∑ n ∈ S, f n) / scale m a k < ε
  rw [← sum_filter_add_sum_filter_not S (fun n => n ≤ Y),add_div]
  have h₄ := (div_le_div_of_nonneg_right h₁ hs.le).trans (hu k)
  linarith only [h₄,(div_le_div_of_nonneg_right h₂ hs.le).trans h₃,hl]

theorem high_bound (m K k l : ℕ) (a : ℝ) (ht : 0 < t) :
    high (indicator m K a) (limitX m a k t) (k+l) / scale m a k ≤ t/2^l := by
  have hp : 0 < 2^(k+l) := by positivity
  have hs := scale_pos m a k
  rw [high,sum_multiples hp,div_le_iff₀ hs]
  refine (sum_le_sum (fun _ _ => bit_le _)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero]
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,pow_add]
  refine (limitX_le m k a ht).trans_eq ?_
  unfold size
  field_simp

end ArithmeticDerivative.Collision.Ordinary.Phase
