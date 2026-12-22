module

public import ArithmeticDerivative.Partial.Rational.Undecidable
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Pi

/-!
# One reading per signed variable

The first r unknowns can have either sign. A product over sign choices trades
degree for a spare reading. The translation below allows the same positive
variable reduction for both signed and nonnegative variables.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

open MvPolynomial

variable {k r n : ℕ}

private def sign (s : Fin r → Bool) (i : Fin k) : ℤ :=
  if h : i.val < r then (if s ⟨i.val,h⟩ then -1 else 1) else 1

private def branchVars (s : Fin r → Bool) : Fin (k+1) → MvPolynomial (Fin (k+1)) ℤ :=
  Fin.cases (X 0) fun i => C (sign s i) * (X i.succ - 1)

private theorem branch_eval (P : MvPolynomial (Fin (k+1)) ℤ) (s : Fin r → Bool)
    (a : ℤ) (z : Fin k → ℤ) :
    eval (Fin.cases a z) (eval₂ C (branchVars s) P) =
      eval (Fin.cases a (fun i => sign s i * (z i - 1))) P := by
  rw [← eval_assoc]
  congr 2
  funext i
  cases i using Fin.cases <;> simp [branchVars]

private theorem signs_cover (h : r ≤ k) (z : Fin k → ℤ) (hz : ∀ i : Fin k, r ≤ i.val → 0 ≤ z i) :
    ∃ s : Fin r → Bool, ∀ i : Fin k, sign s i * (|z i| + 1 - 1) = z i := by
  refine ⟨fun i => decide (z (i.castLE h) < 0),fun i => ?_⟩
  rw [add_sub_cancel_right]
  unfold sign
  split_ifs with hi hneg
  · simp only [decide_eq_true_eq] at hneg
    change z i < 0 at hneg
    rw [abs_of_neg hneg,neg_one_mul,neg_neg]
  · simp only [decide_eq_true_eq,not_lt] at hneg
    change 0 ≤ z i at hneg
    rw [abs_of_nonneg hneg,one_mul]
  · rw [abs_of_nonneg (hz i (by omega)),one_mul]

/-- The parameter is left untouched. Exactly the first r variables are signed. -/
theorem signProduct (h : r ≤ k) (P : MvPolynomial (Fin (k+1)) ℤ) :
    ∃ f : Expr (k+1), ∀ a : ℕ, positiveZero f a ↔
      ∃ z : Fin k → ℤ, (∀ i : Fin k, r ≤ i.val → 0 ≤ z i) ∧ eval (Fin.cases (a : ℤ) z) P = 0 := by
  obtain ⟨f,hf⟩ := exists_expression (∏ s : Fin r → Bool, eval₂ C (branchVars s) P)
  refine ⟨f,fun a => ?_⟩
  have he (z : Fin k → ℤ) : f.value (Fin.cases (a : ℤ) z) = 0 ↔
      ∃ s : Fin r → Bool, eval (Fin.cases (a : ℤ) (fun i => sign s i * (z i - 1))) P = 0 := by
    rw [hf,map_prod,Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ,true_and,branch_eval]
  constructor
  · rintro ⟨z,hz,hval⟩
    obtain ⟨s,hs⟩ := (he z).mp hval
    refine ⟨_,fun i hi => ?_,hs⟩
    have := hz i
    rw [sign,dite_eq_right (not_lt.mpr hi),one_mul]
    omega
  · rintro ⟨z,hz,hval⟩
    obtain ⟨s,hs⟩ := signs_cover h z hz
    refine ⟨fun i => |z i|+1,fun i => by dsimp; positivity,(he _).mpr ⟨s,?_⟩⟩
    rw [funext hs,hval]

/-- Treat the last unknown as nonnegative and all preceding ones as signed.
This is the common input format of the depth-three and depth-two reductions. -/
theorem lastNonnegative {A : ℕ → Prop} (P : MvPolynomial (Fin (r+1+1)) ℤ)
    (hP : ∀ a : ℕ, A a ↔ ∃ z : Fin (r+1) → ℤ, 0 ≤ z (Fin.last r) ∧
      eval (Fin.cases (a : ℤ) z) P = 0) :
    ∃ f : Expr (r+1+1), ∀ a, A a ↔ positiveZero f a := by
  obtain ⟨f,hf⟩ := signProduct (Nat.le_succ r) P
  refine ⟨f,fun a => ?_⟩
  rw [hP,hf]
  refine exists_congr fun z => and_congr_left' ?_
  constructor
  · intro hz i hi
    have he : i = Fin.last r := Fin.ext (by simp; omega)
    rwa [he]
  exact fun h => h (Fin.last r) le_rfl

/-- Unlike the common-offset test, this construction uses the full level. -/
theorem allSlotsTest (hk : k ≤ 2^(n+2)) (P : MvPolynomial (Fin k) ℤ) :
    ∃ j : ℕ, 0 < j ∧ ∃ F : ℕ → ℚ → ℚ, Family (n+2) j F ∧
      (Dense {x | F 0 x = 0} ↔ ∃ z, eval z P = 0) ∧
      ({x | F 0 x = 0} = {0} ↔ ¬∃ z, eval z P = 0) := by
  obtain ⟨f,hf⟩ := signProduct (le_refl k) (rename Fin.succ P)
  obtain ⟨h,g⟩ := positiveTest (slots hk) f
  have he : positiveZero f 0 ↔ ∃ z, eval z P = 0 := by
    rw [hf]
    refine exists_congr fun z => ?_
    have ht : ∀ i : Fin k, k ≤ i.val → 0 ≤ z i := fun i hi => (not_le.mpr i.isLt hi).elim
    rw [and_iff_right ht,eval_rename]
    simp [Function.comp_def]
  exact ⟨_,Nat.succ_pos _,_,h,(g 0).1.trans he,(g 0).2.trans (not_congr he)⟩

end ArithmeticDerivative.HigherOperators.Branching.Level
