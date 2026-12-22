module

public import NumberTheory.Distribution.Moving.ResidueLimits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cesàro limits from convergence at fixed residues
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Finset Filter Topology

def cesaro (f : ℕ → ℝ) (N : ℕ) := (∑ k ∈ range N, f k) / N

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem cesaro_of_limit (hf : Tendsto f atTop (𝓝 a)) : Tendsto (cesaro f) atTop (𝓝 a) :=
  hf.cesaro.congr fun n => by rw [cesaro,div_eq_inv_mul]

theorem cesaro_sub (hf : Tendsto (cesaro f) atTop (𝓝 a))
    (hg : Tendsto (cesaro g) atTop (𝓝 b)) :
    Tendsto (cesaro (fun n => f n - g n)) atTop (𝓝 (a-b)) :=
  (hf.sub hg).congr fun n => by rw [cesaro,cesaro,cesaro,sum_sub_distrib,sub_div]

theorem cesaro_le (hf : Tendsto (cesaro f) atTop (𝓝 a))
    (hg : Tendsto (cesaro g) atTop (𝓝 b)) (he : ∀ᶠ n in atTop, f n ≤ g n) : a ≤ b := by
  have ht : Tendsto (fun n => max (f n - g n) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => (max_eq_right (sub_nonpos.mpr h)).symm)
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto (cesaro_sub hf hg) (cesaro_of_limit ht) ?_
  exact .of_forall fun _ => div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => le_max_left _ _) (by positivity)

theorem cesaro_sum {ι : Type*} (D : Finset ι) {F : ι → ℕ → ℝ} {x : ι → ℝ}
    (h : ∀ i ∈ D, Tendsto (cesaro (F i)) atTop (𝓝 (x i))) :
    Tendsto (cesaro fun n => ∑ i ∈ D, F i n) atTop (𝓝 (∑ i ∈ D, x i)) := by
  refine (tendsto_finsetSum D h).congr fun N => ?_
  simp only [cesaro,← sum_div]
  rw [sum_comm]

theorem cesaro_periodic {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    Tendsto (cesaro fun k => g (k%m)) atTop (𝓝 (∑ r ∈ range m, (1/(m:ℝ))*g r)) := by
  have h (r : ℕ) (hr : r ∈ range m) : Density (fun n => n%m = r) (1/(m:ℝ)) := by
    apply density_of_blocks
    intro ε he
    refine ⟨m,hm,fun j => ?_⟩
    rw [sum_eq_single_of_mem r hr]
    · rw [bit_yes (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr)]),
        mul_one_div,div_self (by positivity),sub_self,abs_zero]
      positivity
    exact fun i hi hne => bit_no (by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hi)]; exact hne)
  have he (k : ℕ) : g (k%m) = ∑ r ∈ range m, bit (k%m = r)*g r := by
    rw [sum_eq_single_of_mem (k%m) (mem_range.mpr (Nat.mod_lt _ hm))]
    · simp
    intro r _ hne
    simp [Ne.symm hne]
  simp_rw [he]
  apply cesaro_sum
  intro r hr
  have hd : Tendsto (freq (fun n => n%m = r)) atTop (𝓝 (1/(m:ℝ))) := h _ hr
  exact (hd.mul_const (g r)).congr fun _ => by rw [freq,cesaro,div_mul_eq_mul_div,sum_mul]

theorem ResidueLimits.cesaro_limit (hf : ResidueLimits f) :
    ∃ c : ℝ, Tendsto (cesaro f) atTop (𝓝 c) := by
  apply limit_of_approx
  intro ε he
  obtain ⟨m,hm,g,hg⟩ := hf.periodic (half_pos he)
  refine ⟨_,_,cesaro_periodic hm g,?_⟩
  let h (k : ℕ) := max (|f k - g (k%m)| - ε/2) 0
  have hh : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.congr'
    (hg.mono fun _ h' => (max_eq_right (sub_nonpos.mpr h')).symm)
  filter_upwards [(cesaro_of_limit hh).eventually (gt_mem_nhds (half_pos he)),
    eventually_gt_atTop 0] with N hn hN
  rw [cesaro,cesaro,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < N by positivity),
    div_le_iff₀ (Nat.cast_pos.mpr hN),← sum_sub_distrib]
  rw [cesaro,div_lt_iff₀ (Nat.cast_pos.mpr hN)] at hn
  apply (abs_sum_le_sum_abs ..).trans
  have H := sum_le_sum (s := range N) (fun k _ =>
    (le_max_left (|f k - g (k%m)| - ε/2) 0 : _ ≤ h k))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at H
  linarith only [H,hn]


theorem cesaro_succ (h : Tendsto (cesaro f) atTop (𝓝 a)) :
    Tendsto (cesaro fun k => f (k+1)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => (↑(n+1:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have hv := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self (by positivity)]
  have he := ((h.comp (tendsto_add_atTop_nat 1)).mul ht).sub
    (tendsto_const_nhds (x := f 0) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_one,sub_zero] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply,cesaro]
  rw [div_mul_div_cancel₀ (by positivity),← sub_div,sum_range_succ',add_sub_cancel_right]

end NumberTheory.Distribution.Moving
