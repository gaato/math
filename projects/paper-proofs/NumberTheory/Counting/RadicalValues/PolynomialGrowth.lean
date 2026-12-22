module

public import NumberTheory.Counting.RadicalValues.ShortIntervals
public import NumberTheory.Counting.RadicalValues.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reducing the polynomial count to estimates for power equations

A single translation absorbs all small inputs and the lower coefficients.
Residue bounds are unchanged by translating the input.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Finset Polynomial Real
open scoped Classical

variable {F : ℤ[X]} {σ : ℝ} {n : ℕ}

/-- The positive solutions in the power-equation estimate. -/
def powerInputs (F : ℤ[X]) (X k e : ℕ) :=
  (Icc 1 X).filter fun n : ℕ => ∃ z : ℕ, 0 < z ∧ F.eval (n : ℤ) = k * (z : ℤ)^e

/-- The only external counting hypothesis, separately for each exponent. -/
def PowerEstimate (F : ℤ[X]) : Prop :=
  ∀ e : ℕ, 2 ≤ e → ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧ ∀ X k : ℕ, 0 < X → 0 < k →
    ((powerInputs F X k e).card : ℝ) ≤ C * ((k:ℝ)*X)^ν

namespace Shift

def offset (F : ℤ[X]) := ∑ i ∈ range F.natDegree, (F.coeff i).natAbs

def shifted (F : ℤ[X]) (n : ℕ) := values F (n + offset F)

private theorem lower_terms (F : ℤ[X]) {x : ℤ} (hx : 1 ≤ x) :
    |F.eval x - F.leadingCoeff * x^F.natDegree| ≤
      (offset F : ℤ) * x^(F.natDegree-1) := by
  rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [offset,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_pow,abs_of_nonneg (by omega : 0 ≤ x),Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by have := mem_range.mp hi; omega)) (abs_nonneg _)

/-- After translating, the leading coefficient one case also has the
exact lower bound needed by the grouping lemmas. -/
theorem lower (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff) (hn : 0 < n) :
    (n : ℤ)^F.natDegree ≤ F.eval (↑(n + offset F) : ℤ) := by
  let x := ((n + offset F : ℕ) : ℤ)
  have hx : 1 ≤ x := by dsimp [x]; omega
  have he : F.natDegree = F.natDegree - 1 + 1 := by omega
  have h := (abs_le.mp (lower_terms F hx)).1
  have hxpow : x^F.natDegree = x^(F.natDegree-1) * x :=
    congrArg (x^·) he |>.trans (pow_succ _ _)
  have hm : x^F.natDegree ≤ F.leadingCoeff * x^F.natDegree :=
    le_mul_of_one_le_left (by positivity) hl
  calc
    _ = (n:ℤ)^(F.natDegree-1) * n := (congrArg ((n:ℤ)^·) he).trans (pow_succ _ _)
    _ ≤ x^(F.natDegree-1) * n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by dsimp [x]; omega) _) (by positivity)
    _ = x^F.natDegree - offset F * x^(F.natDegree-1) := by
      rw [hxpow, show x = n + (offset F : ℤ) by simp [x]]
      ring
    _ ≤ F.eval x := by linarith

theorem positive (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff) (hn : 0 < n) :
    0 < F.eval (↑(n + offset F) : ℤ) := lt_of_lt_of_le (by positivity) (lower hd hl hn)

theorem growth (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n →
      n^F.natDegree ≤ shifted F n ∧ shifted F n ≤ B*n^F.natDegree := by
  let B := F.leadingCoeff.natAbs + offset F
  have hB : 0 < B := Nat.add_pos_left (Int.natAbs_pos.mpr hl.ne') _
  refine ⟨B*(1+offset F)^F.natDegree,by positivity,fun n hn => ?_⟩
  have hv : (shifted F n : ℤ) = F.eval (↑(n + offset F) : ℤ) :=
    Int.natAbs_of_nonneg (positive hd hl hn).le
  constructor
  · exact_mod_cast (lower hd hl hn).trans_eq hv.symm
  let x := n + offset F
  have hx : 1 ≤ (x : ℤ) := by dsimp [x]; omega
  have hu : shifted F n ≤ B*x^F.natDegree := by
    apply Int.ofNat_le.mp
    rw [hv,Nat.cast_mul,Nat.cast_pow]
    have h := (abs_le.mp (lower_terms F hx)).2
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.sub_le F.natDegree 1))
      (Nat.cast_nonneg (offset F) (α := ℤ))
    rw [show (B:ℤ) = F.leadingCoeff + offset F by
      unfold B; rw [Nat.cast_add,Int.natAbs_of_nonneg hl.le]]
    change F.eval (x : ℤ) ≤ _
    linarith
  refine hu.trans ?_
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by rw [add_mul,one_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _) _)

theorem shifted_classes (F : ℤ[X]) (m : ℕ) :
    (classes (shifted F) m).card ≤ (classes (values F) m).card := by
  apply card_le_card_of_injOn (fun r : ℕ => (r + offset F) % m)
  · intro r hr
    obtain ⟨h,n,rfl,he⟩ := mem_filter.mp hr
    have hp : 0 < m := (Nat.zero_le _).trans_lt (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),n+offset F,
      ((Nat.mod_modEq n m).add_right (offset F)).symm,he⟩
  intro a ha b hb he
  exact (Nat.ModEq.add_right_cancel' (offset F) he).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

private theorem shifted_powers (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff)
    {e : ℕ} (he : 2 ≤ e) (T k : ℕ) :
    (powers (shifted F) T k e).card ≤ (powerInputs F (T + offset F) k e).card := by
  apply card_le_card_of_injOn (fun n => n + offset F)
  · intro n hn
    obtain ⟨hi,z,hz⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    have hp := positive hd hl ha
    have hval : F.eval (↑(n + offset F) : ℤ) = k * (z:ℤ)^e :=
      (Int.natAbs_of_nonneg hp.le).symm.trans (by exact_mod_cast hz)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans (Nat.le_add_right ..),
      Nat.add_le_add_right hb _⟩,z,?_,hval⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_pow (by omega : e ≠ 0),mul_zero] at hval
    exact hp.ne' hval
  exact fun _ _ _ _ => Nat.add_right_cancel

private theorem one_exponent (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff)
    (hP : PowerEstimate F) (hσ : 0 < σ) {e : ℕ} (he : 2 ≤ e) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 0 < T → ∀ k ∈ Icc 1 T,
      ((powers (shifted F) T k e).card:ℝ) ≤ A*(T:ℝ)^σ := by
  obtain ⟨C,hC,h⟩ := hP e he (σ/2) (by positivity)
  refine ⟨C*(1+(offset F:ℝ))^(σ/2),by positivity,fun T hT k hk => ?_⟩
  obtain ⟨ha,hb⟩ := mem_Icc.mp hk
  have h₁ : k*(T+offset F) ≤ (1+offset F)*T^2 := by
    rw [sq,← mul_assoc,mul_comm _ (T:ℕ)]
    refine Nat.mul_le_mul hb ?_
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hT) _
  refine (Nat.cast_le.mpr (shifted_powers hd hl he T k)).trans
    ((h _ _ (by positivity) ha).trans ?_)
  rw [mul_assoc,← scaled_power (K := T) (n := 2) (by decide) σ]
  norm_num only [Nat.cast_ofNat]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₁) (by positivity)) hC.le

private theorem bounded_exponents (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff)
    (hP : PowerEstimate F) (hσ : 0 < σ) (L : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 0 < T → ∀ k ∈ Icc 1 T, ∀ e ∈ Icc 2 L,
      ((powers (shifted F) T k e).card:ℝ) ≤ A*(T:ℝ)^σ := by
  induction L with
  | zero => exact ⟨1,zero_lt_one,by simp⟩
  | succ L ih =>
    obtain ⟨A,hA,h⟩ := ih
    by_cases he : 2 ≤ L+1
    · obtain ⟨B,hB,g⟩ := one_exponent hd hl hP hσ he
      refine ⟨max A B,by positivity,fun T hT k hk e m => ?_⟩
      obtain ⟨a,b⟩ := mem_Icc.mp m
      rcases b.eq_or_lt with rfl|b
      · exact (g T hT k hk).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      · exact (h T hT k hk e (mem_Icc.mpr ⟨a,Nat.le_of_lt_succ b⟩)).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact ⟨A,hA,fun _ _ _ _ _ h => False.elim (he ((mem_Icc.mp h).1.trans (mem_Icc.mp h).2))⟩

theorem controlled (hd : 0 < F.natDegree) (hl : 0 < F.leadingCoeff)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) (hP : PowerEstimate F) :
    PowerControlled (shifted F) := by
  intro L σ hσ
  obtain ⟨A,hA,h⟩ := bounded_exponents hd hl hP hσ L
  obtain ⟨B,hB,g⟩ := PolynomialRoots.subpower hd hs hσ
  refine ⟨max A B,by positivity,fun T hT =>
    ⟨⌊max A B*(T : ℝ)^σ⌋₊,Nat.floor_le (by positivity),?_⟩⟩
  constructor
  · intro m hm
    obtain ⟨hm,hmt⟩ := mem_Icc.mp hm
    apply (shifted_classes F m).trans
    apply Nat.le_floor
    exact (g _ hm).trans (mul_le_mul (le_max_right ..)
      (rpow_le_rpow (by positivity) (by exact_mod_cast hmt) hσ.le)
      (by positivity) (by positivity))
  · intro k hk e he
    exact Nat.le_floor ((h T hT k hk e he).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))

end Shift

/-- Count precisely the positive polynomial values at positive inputs.
Both cutoffs are real and the original input is unshifted. -/
def radicalInputs (F : ℤ[X]) (X Y : ℝ) :=
  (Icc 1 ⌊X⌋₊).filter fun n : ℕ =>
    0 < F.eval (n:ℤ) ∧ (UniqueFactorizationMonoid.radical (values F n) : ℕ) ≤ Y

theorem Shift.input_count (F : ℤ[X]) (X Y : ℝ) :
    (radicalInputs F X Y).card ≤ offset F + (inputs (shifted F) ⌊X⌋₊ ⌊Y⌋₊).card := by
  let S := inputs (shifted F) ⌊X⌋₊ ⌊Y⌋₊
  let r := offset F
  have hs : radicalInputs F X Y ⊆ Icc 1 r ∪ S.image (fun n => n+r) := by
    intro n hn
    obtain ⟨hi,_,hr⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    rcases le_or_gt n r with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨ha,h⟩)
    refine mem_union_right _ (mem_image.mpr ⟨n-r,?_,Nat.sub_add_cancel h.le⟩)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Nat.le_floor ?_⟩
    rwa [shifted,show n-r+offset F = n from Nat.sub_add_cancel h.le]
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ card_image_le))
  rw [Nat.card_Icc]
  dsimp [r]
  omega

end NumberTheory.Counting.RadicalValues
