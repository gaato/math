module

public import NumberTheory.Correlations.Congruences
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A length cutoff depending on an odd residue

For odd u the residue of q*u is uniform modulo an odd b coprime to q,
up to an absolute counting error. The multiplier q can vary arbitrarily.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real NumberTheory.Distribution

variable {b q r : ℕ} {s t : ℝ}

/-- Length of the allowed part of the interval from 0 to t. -/
def clip (t z : ℝ) := min t (exp z)

/-- Each residue represents a fraction 1/(2b) of all positive integers. -/
def average (b : ℕ) (f : ℕ → ℝ) := (∑ r ∈ range b, f r) / (2*b)

/-- Sample a residue-dependent length at mesh 1/s. -/
def sampled (b q : ℕ) (s t : ℝ) (f : ℕ → ℝ) :=
  (∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit (¬2 ∣ u ∧ (u:ℝ) ≤ exp (f (q*u % b)) * s)) / s

private theorem one_class (hb : 0 < b) (ho : b.Coprime 2) (hq : b.Coprime q) (hr : r < b) :
    ∃ a, ∀ u : ℕ, (¬2 ∣ u ∧ q*u % b = r) ↔ u ≡ a [MOD 2*b] := by
  obtain ⟨v,hv,he⟩ := NumberTheory.linear_residue hb hq (b-r)
  have hv' : q*v ≡ r [MOD b] := by
    have h₁ := Nat.modEq_zero_iff_dvd.mpr ((he v).mpr (Nat.mod_eq_of_lt hv))
    have h₂ : b-r+r ≡ 0 [MOD b] := by rw [Nat.sub_add_cancel hr.le]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    exact Nat.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)
  obtain ⟨a,h₂,hb'⟩ := Nat.chineseRemainder ho.symm 1 v
  refine ⟨a,fun u => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ho.symm]
  have he₂ : ¬2 ∣ u ↔ u ≡ a [MOD 2] := by
    have : u ≡ 1 [MOD 2] ↔ ¬2 ∣ u := by unfold Nat.ModEq; omega
    rw [← this]
    exact ⟨fun h => h.trans h₂.symm,fun h => h.trans h₂⟩
  rw [he₂]
  have ha := (hb'.mul_left q).trans hv'
  have h₀ : q*u % b = r ↔ q*u ≡ r [MOD b] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hr]
  rw [h₀]
  exact and_congr_right fun _ => ⟨fun h => Nat.ModEq.cancel_left_of_coprime hq (h.trans ha.symm),
    fun h => (h.mul_left q).trans ha⟩

private theorem class_count (hb : 0 < b) (ho : b.Coprime 2) (hq : b.Coprime q)
    (hs : 0 < s) (ht : 0 < t) (hr : r < b) (z : ℝ) :
    |(∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit ((¬2 ∣ u ∧ q*u % b = r) ∧ (u:ℝ) ≤ exp z * s)) -
       clip t z * s / (2*b)| ≤ 2 := by
  obtain ⟨a,ha⟩ := one_class hb ho hq hr
  let M := ⌊clip t z * s⌋₊
  have hp : 0 < clip t z := lt_min ht (exp_pos _)
  have hm : M ≤ ⌊t*s⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le)
  have hsum : (∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit ((¬2 ∣ u ∧ q*u % b = r) ∧ (u:ℝ) ≤ exp z * s)) =
      total (fun u => bit (u ≡ a [MOD 2*b])) M := by
    have h (u : ℕ) (hu : u ∈ Ioc 0 ⌊t*s⌋₊) :
        bit ((¬2 ∣ u ∧ q*u % b = r) ∧ (u:ℝ) ≤ exp z * s) =
        if u ≤ M then bit (u ≡ a [MOD 2*b]) else 0 := by
      have he : u ≤ M ↔ (u:ℝ) ≤ exp z * s := by
        rw [show M = ⌊clip t z * s⌋₊ by rfl,Nat.le_floor_iff (by positivity),clip,
          min_mul_of_nonneg _ _ hs.le,le_min_iff,and_iff_right
            ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hu).2)]
      rw [ha,← he]
      by_cases hh : u ≤ M <;> simp [hh]
    have hf : (Ioc 0 ⌊t*s⌋₊).filter (fun u => u ≤ M) = Ioc 0 M := by
      ext; simp; omega
    rw [sum_congr rfl h,← sum_filter,hf]
    rfl
  rw [hsum]
  have hc := NumberTheory.Correlations.residue_count
    (show 0 < 2*b by omega) a M
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  have hfloor : |(M:ℝ)/(2*b) - clip t z*s/(2*b)| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*b),div_le_iff₀ (by positivity),abs_le]
    have hn : (1:ℝ) ≤ b := by exact_mod_cast hb
    have h₁ : (M:ℝ) ≤ clip t z*s := Nat.floor_le (by positivity)
    have h₂ : clip t z*s < (M:ℝ)+1 := Nat.lt_floor_add_one _
    constructor <;> linarith only [hn,h₁,h₂]
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hfloor).trans (by norm_num))

theorem sample_error (hb : 0 < b) (ho : b.Coprime 2) (hq : b.Coprime q)
    (hs : 0 < s) (ht : 0 < t) (f : ℕ → ℝ) :
    |sampled b q s t f - average b (fun r => clip t (f r))| ≤ 2*b/s := by
  have split (u : ℕ) : bit (¬2 ∣ u ∧ (u:ℝ) ≤ exp (f (q*u % b))*s) =
      ∑ r ∈ range b, bit ((¬2 ∣ u ∧ q*u % b = r) ∧ (u:ℝ) ≤ exp (f r)*s) := by
    rw [sum_eq_single_of_mem (q*u % b) (mem_range.mpr (Nat.mod_lt _ hb))]
    · simp
    intro r _ h
    exact bit_no (fun hh => h hh.1.2.symm)
  have hdiv (x y : ℝ) : x/s - y = (x-y*s)/s := by field_simp
  rw [sampled,average,hdiv]
  simp_rw [split]
  rw [sum_comm,div_mul_eq_mul_div,sum_mul,sum_div,← sum_sub_distrib,abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm (b:ℝ)] using
    sum_le_sum (s := range b) fun r hr => class_count hb ho hq hs ht (mem_range.mp hr) (f r)

end ArithmeticDerivative.Collision.Ordinary.Phase
