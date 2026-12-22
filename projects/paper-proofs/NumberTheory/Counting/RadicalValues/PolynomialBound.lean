module

public import NumberTheory.Counting.RadicalValues.PolynomialGrowth
public import NumberTheory.Counting.RadicalValues.TwoCutoffs
public import NumberTheory.Counting.RadicalValues.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform two-parameter bounds for separable polynomial values -/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Real Polynomial Finset

variable {σ : ℝ} {F : ℤ[X]} {f : ℕ → ℕ} {B d : ℕ}

/-- Absorb the small exponent loss into X alone, using the trivial bound
when the radical cutoff exceeds the square of the input limit. -/
theorem Controlled.quadratic_balance (hf : Controlled f)
    (hB : 0 < B) (hg : ∀ n : ℕ, 0 < n → n^2 ≤ f n ∧ f n ≤ B*n^2) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < X → 0 < Y →
      ((inputs f X Y).card:ℝ) ≤ C*(X:ℝ)^σ * max ((X:ℝ)^((2:ℝ)/5)) (√Y) := by
  obtain ⟨A,hA,h⟩ := hf.growth_count hB hg (s := 1/10+σ/10) (by linarith)
  refine ⟨max A 1,by positivity,fun X Y hx hy => ?_⟩
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  apply balance_count (k := 4) (by decide) (by norm_num) hx' hy' hA hσ
  · exact Nat.cast_le.mpr ((card_le_card (filter_subset ..)).trans
      (by rw [Nat.card_Icc]; omega))
  simpa only [Nat.cast_max,Nat.cast_pow] using h X Y

def polynomialScale (d : ℕ) (X Y : ℝ) :=
  if d = 2 then min (max (X^((2:ℝ)/5)) (√Y)) (Y^((2:ℝ)/3)) else √Y

theorem PowerControlled.polynomial_bound (hf : PowerControlled f)
    (hd : 2 ≤ d) (hB : 0 < B) (hg : ∀ n : ℕ, 0 < n → n^d ≤ f n ∧ f n ≤ B*n^d)
    (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < X → 0 < Y →
      ((inputs f X Y).card:ℝ) ≤ C*(X:ℝ)^σ * polynomialScale d X Y := by
  rcases hd.eq_or_lt with e|h
  · subst d
    obtain ⟨A,hA,h₁⟩ := hf.controlled.quadratic_balance hB hg hσ
    obtain ⟨D,hD,h₂⟩ := hf.quadratic_growth_count (by decide : 0 < 2) hB hg hσ
    refine ⟨max A D,by positivity,fun X Y hX hY => ?_⟩
    rw [polynomialScale,ite_eq_left rfl,mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ((h₁ X Y hX hY).trans ?_) ((h₂ X Y hY).trans ?_)
    · gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
  have he (n : ℕ) (hn : 0 < n) : n^3 ≤ f n ∧ f n ≤ B*n^d :=
    ⟨(Nat.pow_le_pow_right hn h).trans (hg n hn).1,(hg n hn).2⟩
  obtain ⟨A,hA,h₁⟩ := hf.growth_count (by omega : 0 < d) hB he hσ
  refine ⟨A,hA,fun X Y _ hY => ?_⟩
  rw [polynomialScale,ite_eq_right h.ne']
  exact h₁ X Y hY

private theorem scale_one {X Y : ℝ} (d : ℕ) (hy : 1 ≤ Y) : 1 ≤ polynomialScale d X Y := by
  have h := Real.one_le_sqrt.mpr hy
  rw [polynomialScale]
  split
  · exact le_min (h.trans (le_max_right ..)) (one_le_rpow hy (by norm_num))
  exact h

private theorem scale_floor (d : ℕ) {X Y : ℝ} (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    polynomialScale d ⌊X⌋₊ ⌊Y⌋₊ ≤ polynomialScale d X Y := by
  have he := Nat.floor_le (by positivity : 0 ≤ X)
  have he' := Nat.floor_le (by positivity : 0 ≤ Y)
  unfold polynomialScale
  split <;> gcongr

/-- The two cutoffs are independent. The only external estimate is for
positive integer solutions of F(n) = k z^e, separately for each e ≥ 2. -/
theorem polynomial_count (hd : 2 ≤ F.natDegree) (hl : 0 < F.leadingCoeff)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) (hP : PowerEstimate F) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((radicalInputs F X Y).card:ℝ) ≤ C*X^σ * polynomialScale F.natDegree X Y := by
  have hp : 0 < F.natDegree := by omega
  obtain ⟨B,hB,g⟩ := Shift.growth hp hl
  have hf := Shift.controlled hp hl hs hP
  obtain ⟨A,hA,h⟩ := hf.polynomial_bound hd hB g hσ
  refine ⟨Shift.offset F + A,by positivity,fun X Y hx hy => ?_⟩
  have hr := scale_one (X := X) F.natDegree hy
  have hr' := scale_one (X := (⌊X⌋₊:ℝ)) F.natDegree
    (by exact_mod_cast (Nat.floor_pos.mpr hy : 1 ≤ ⌊Y⌋₊) : 1 ≤ (⌊Y⌋₊:ℝ))
  have hl' := Shift.input_count F X Y
  refine (Nat.cast_le.mpr hl').trans ?_
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add ?_ ((h _ _ (Nat.floor_pos.mpr hx) (Nat.floor_pos.mpr hy)).trans ?_)
  · rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_rpow hx hσ.le) hr)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hσ.le) hA.le)
      (scale_floor _ hx hy) (zero_le_one.trans hr') (by positivity)

theorem PowerControlled.estimate (h : PowerControlled (values F)) : PowerEstimate F := by
  classical
  intro e he σ hσ
  obtain ⟨A,hA,g⟩ := h e σ hσ
  refine ⟨A,hA,fun X k hX hk => ?_⟩
  obtain ⟨D,hD,hg⟩ := g (k*X) (by positivity)
  have hs : powerInputs F X k e ⊆ powers (values F) (k*X) k e := by
    intro n hn
    obtain ⟨hi,z,_,hz⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans (Nat.le_mul_of_pos_left _ hk)⟩,z,?_⟩
    rw [values,hz,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]
  have hb := hg.power k (mem_Icc.mpr ⟨hk,Nat.le_mul_of_pos_right _ hX⟩)
    e (mem_Icc.mpr ⟨he,le_rfl⟩)
  rw [Nat.cast_mul] at hD
  exact (Nat.cast_le.mpr ((card_le_card hs).trans hb)).trans hD

theorem square_estimate : PowerEstimate (X^2 + 1 : ℤ[X]) := by
  apply PowerControlled.estimate
  rw [show values (X^2 + 1 : ℤ[X]) = squarePlusOne by
    funext n
    simp only [values,squarePlusOne,eval_add,eval_pow,eval_X,eval_one]
    exact_mod_cast (Int.natAbs_natCast (n^2+1))]
  exact square_power_controlled

/-- The quadratic minimum for T²+1, without an external power estimate. -/
theorem square_polynomial_count (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      ((radicalInputs (X^2+1) x y).card:ℝ) ≤
        C*x^σ * min (max (x^((2:ℝ)/5)) (√y)) (y^((2:ℝ)/3)) := by
  have hd : (X^2+1 : ℤ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have hl : 0 < (X^2+1 : ℤ[X]).leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt' (by simp),leadingCoeff_X_pow]
    decide
  have hs : ((X^2+1 : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,Separable]
    refine ⟨1,C (-1/2) * X, ?_⟩
    rw [derivative_add,derivative_X_pow,derivative_one]
    norm_num
    have h : C ((1:ℚ) / 2) * C 2 = (1 : ℚ[X]) := by rw [← map_mul]; norm_num
    linear_combination -(X^2) * h
  simpa only [polynomialScale,hd,↓reduceIte] using
    polynomial_count hd.ge hl hs square_estimate hσ

/-- The elementary lower bound uses only positive leading coefficient and degree two.
Once the square root of Y exceeds a fixed threshold, a translated initial
segment supplies a positive proportion of that many inputs. -/
theorem quadratic_lower (hd : F.natDegree = 2) (hl : 0 < F.leadingCoeff) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ X^2 →
      C * ((Shift.offset F : ℝ) + 1) ≤ √Y →
      √Y ≤ C * ((radicalInputs F X Y).card:ℝ) := by
  classical
  obtain ⟨B,hB,hg⟩ := Shift.growth (show 0 < F.natDegree by omega) hl
  rw [hd] at hg
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  refine ⟨4*B,by positivity,fun x y hx hy hyx h => ?_⟩
  let r := √y/(2*B)
  have hr : (2*B : ℝ)*r = √y := mul_div_cancel₀ _ (by positivity)
  have he : 2*((Shift.offset F:ℝ)+1) ≤ r := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*B)).mpr
    linarith
  have hr' : 0 ≤ r := by unfold r; positivity
  have hx' : √y ≤ x := Real.sqrt_le_iff.mpr ⟨by positivity,hyx⟩
  have hc : ⌊r⌋₊ ≤ (radicalInputs F x y).card := by
    have hcard : (Icc 1 ⌊r⌋₊).card = ⌊r⌋₊ := by simp [Nat.card_Icc]
    refine hcard.ge.trans (card_le_card_of_injOn (fun n => n + Shift.offset F) ?_
      (fun _ _ _ _ e => Nat.add_right_cancel e))
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    have hn'' : (n:ℝ) ≤ r := (Nat.cast_le.mpr hn').trans (Nat.floor_le hr')
    have hp := Shift.positive (show 0 < F.natDegree by omega) hl hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.trans (Nat.le_add_right ..),Nat.le_floor ?_⟩,hp,?_⟩
    · rw [Nat.cast_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Shift.offset F)]
    · have hg' := (Nat.radical_le_self_iff.mpr
        (Int.natAbs_pos.mpr hp.ne').ne').trans (hg n hn).2
      refine (Nat.cast_le.mpr hg').trans ?_
      push_cast
      calc
        _ ≤ (2*B:ℝ)^2 * r^2 :=
          mul_le_mul (by nlinarith) (by gcongr) (by positivity) (by positivity)
        _ = y := by rw [← mul_pow,hr,Real.sq_sqrt (by positivity)]
  have hc' : (⌊r⌋₊:ℝ) ≤ (radicalInputs F x y).card := Nat.cast_le.mpr hc
  have h₂ : r ≤ 2 * ((radicalInputs F x y).card:ℝ) := by
    linarith [Nat.lt_floor_add_one r,Nat.cast_nonneg (α := ℝ) (Shift.offset F)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (B:ℝ))]

end NumberTheory.Counting.RadicalValues
