module

public import ArithmeticDerivative.Concentration.Phase.Layer
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncating the two-adic decomposition to a fixed window
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K k j : ℕ} {a t u : ℝ}

def high (f : ℕ → ℝ) (X r : ℕ) := ∑ n ∈ Ioc 0 X with 2^r ∣ n, f n
def low (f : ℕ → ℝ) (X r : ℕ) := ∑ n ∈ Ioc 0 X with ¬2^r ∣ n, f n

theorem split (f : ℕ → ℝ) (X r : ℕ) : high f X r + low f X r = total f X :=
  sum_filter_add_sum_filter_not _ _ _

theorem exact_layer (f : ℕ → ℝ) (X r : ℕ) :
    high f X r - high f X (r+1) =
      ∑ i ∈ Ioc 0 (X / 2^r) with ¬2 ∣ i, f (2^r*i) := by
  have hp : 0 < 2^r := by positivity
  have he : high f X (r+1) =
      high (fun n => if 2^(r+1) ∣ n then f n else 0) X r := by
    unfold high
    rw [← sum_filter,filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨hn,hd⟩ => ⟨hn,(pow_dvd_pow 2 (Nat.le_succ r)).trans hd,hd⟩,
      fun ⟨hn,_,hd⟩ => ⟨hn,hd⟩⟩
  rw [he,high,high,sum_multiples hp,sum_multiples hp,Nat.floor_div_natCast,Nat.floor_natCast,
    ← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [mul_comm i,pow_succ,Nat.mul_dvd_mul_iff_left hp]
  by_cases h : 2 ∣ i <;> simp [h]

theorem weight_mul_pow {i : ℕ} (hi : 0 < i) (r : ℕ) :
    slopeWeight (2^r*i) = 2^r * slopeWeight i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,mul_right_comm,weight_double _ (by positivity),ih,pow_succ]
    ring

theorem low_moment : ∃ C : ℝ, 0 < C ∧
    ∀ X r, low (fun n => slopeWeight n ^ 2) X r ≤ C * 2^r * X := by
  obtain ⟨C,hc,h⟩ := odd_moment
  have hC : 0 < C := by linarith
  refine ⟨C,hC,fun X r => ?_⟩
  let f := fun n => slopeWeight n ^ 2
  induction r with
  | zero => simp [low]; positivity
  | succ r ih =>
    have hu : high f X r - high f X (r+1) ≤ C*2^r*X := by
      rw [exact_layer]
      have hx : (↑(X / 2^r):ℝ) * (2:ℝ)^r ≤ X := by
        exact_mod_cast Nat.div_mul_le_self X (2^r)
      calc
        _ = ((2:ℝ)^r)^2 * ∑ i ∈ Ioc 0 (X / 2^r) with ¬2 ∣ i, slopeWeight i ^ 2 := by
            rw [mul_sum]
            exact sum_congr rfl (fun i hi => by
              rw [show f (2^r*i) = slopeWeight (2^r*i) ^ 2 from rfl,
                weight_mul_pow (mem_Ioc.mp (mem_filter.mp hi).1).1,mul_pow])
        _ ≤ ((2:ℝ)^r)^2 * (C * ↑(X / 2^r)) :=
          mul_le_mul_of_nonneg_left (h _) (by positivity)
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hx
                      (by positivity : 0 ≤ C*2^r)]
    rw [pow_succ]
    change low f X r ≤ _ at ih
    change low f X (r+1) ≤ _
    linarith only [ih,hu,split f X r,split f X (r+1)]

def size (m : ℕ) (a : ℝ) (k : ℕ) := 2^k * scale m a k

def limitX (m : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) := ⌊t * size m a k⌋₊

def whole (m K : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) :=
  inverseCount m K a (limitX m a k t) / scale m a k

def indicator (m K : ℕ) (a : ℝ) (n : ℕ) := bit (success m K a n)

def band (m K : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) (l : ℕ) :=
  (high (indicator m K a) (limitX m a k t) (k-l) -
   high (indicator m K a) (limitX m a k t) (k+l+1)) / scale m a k

theorem size_pos (m : ℕ) (a : ℝ) (k : ℕ) : 0 < size m a k :=
  mul_pos (by positivity) (scale_pos ..)

theorem size_eq (m : ℕ) (a : ℝ) (k : ℕ) :
    size m a k = unitScale m * base a ^ k := by
  unfold size scale base
  rw [mul_pow]
  ring

theorem scale_add (m : ℕ) (a : ℝ) (k j : ℕ) :
    scale m a (k+j) = scale m a k * step a ^ j := by
  rw [scale,scale,pow_add,mul_assoc]

theorem size_add (m : ℕ) (a : ℝ) (k j : ℕ) :
    size m a (k+j) = size m a k * base a ^ j := by
  rw [size_eq,size_eq,pow_add,mul_assoc]

theorem high_eq (m K j : ℕ) (a t : ℝ) :
    high (indicator m K a) (limitX m a j t) j -
      high (indicator m K a) (limitX m a j t) (j+1) =
      layer m K a j t * scale m a j := by
  have he : limitX m a j t / 2^j = cut m a j t := by
    rw [limitX,← Nat.floor_div_natCast,Nat.cast_pow,Nat.cast_ofNat,size,cut]
    congr 1
    field_simp
  rw [exact_layer,he,layer,div_mul_cancel₀ _ (scale_pos ..).ne',sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : 2 ∣ u <;> simp [h,indicator]

def pair (a t : ℝ) (j : ℕ) :=
  profile a (t*base a^(j+1)) / step a^(j+1) +
    step a^(j+1) * profile a (t/base a^(j+1))

def window (a t : ℝ) (l : ℕ) :=
  profile a t + ∑ j ∈ range l, pair a t j

theorem band_succ (m K : ℕ) (a t : ℝ) (hk : j+1 ≤ k) :
    band m K a k t (j+1) = band m K a k t j +
      (layer m K a (k-(j+1)) (t*base a^(j+1)) / step a^(j+1) +
       step a^(j+1) * layer m K a (k+(j+1)) (t/base a^(j+1))) := by
  have he : limitX m a (k-(j+1)) (t*base a^(j+1)) = limitX m a k t := by
    rw [limitX,limitX,mul_assoc,mul_comm (base a^_),← size_add,Nat.sub_add_cancel hk]
  have he' : limitX m a (k+(j+1)) (t/base a^(j+1)) = limitX m a k t := by
    have hp := base_pos a
    rw [limitX,limitX,size_add,mul_comm (size ..),← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have hu := high_eq m K (k-(j+1)) a (t*base a^(j+1))
  have hv := high_eq m K (k+(j+1)) a (t/base a^(j+1))
  rw [he,show k-(j+1)+1 = k-j by omega] at hu
  rw [he',scale_add] at hv
  have hd : scale m a (k-(j+1)) * step a^(j+1) = scale m a k := by
    rw [← scale_add,Nat.sub_add_cancel hk]
  have hh := congrArg (fun z => z * step a^(j+1)) hu
  rw [mul_assoc (layer ..),hd] at hh
  have hs := scale_pos m a k
  have hs' := step_pos a
  unfold band
  rw [show k+j+1=k+(j+1) by omega]
  field_simp
  linarith only [hh,congrArg (fun z => z * step a^(j+1)) hv]

theorem band_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) (l : ℕ) :
    Tendsto (fun k => band m K a k t l) atTop (𝓝 (window a t l)) := by
  induction l with
  | zero =>
    have he (k : ℕ) : band m K a k t 0 = layer m K a k t := by
      simp only [band,Nat.sub_zero,Nat.add_zero,high_eq,mul_div_cancel_right₀ _
        (scale_pos m a k).ne']
    simp only [he,window,range_zero,sum_empty,add_zero]
    exact layer_limit hm K ha ht
  | succ j ih =>
    have hp := base_pos a
    have hn : Tendsto (fun k : ℕ => k-(j+1)) atTop atTop :=
      tendsto_atTop.2 (fun n => (eventually_ge_atTop (n+j+1)).mono fun k hk => by omega)
    have hq : Tendsto (fun k : ℕ => k+(j+1)) atTop atTop :=
      tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun k hk => by omega)
    have hu := ((layer_limit hm K ha (show 0 < t*base a^(j+1) by positivity)).comp hn).div_const
      (step a^(j+1))
    have hv := ((layer_limit hm K ha (show 0 < t/base a^(j+1) by positivity)).comp hq).const_mul
      (step a^(j+1))
    rw [window,sum_range_succ,← add_assoc]
    apply (ih.add (hu.add hv)).congr'
    filter_upwards [eventually_ge_atTop (j+1)] with k hk
    exact (band_succ m K a t hk).symm

end ArithmeticDerivative.Collision.Ordinary.Phase
