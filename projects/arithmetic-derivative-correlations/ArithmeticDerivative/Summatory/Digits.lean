module

public import NumberTheory.Distribution.Means
public import ArithmeticDerivative.Generalized.Basic
public import NumberTheory.PrimeSeries.Majorant
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Factorial slopes and digit sums

Summing d(n)/n is the same as evaluating this additive function on
the factorial. Legendre's formula gives the error prime by prime.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Distribution NumberTheory.PrimeSeries
open Finset Filter Topology Real Generalized

variable {d : ℕ → ℝ} {q N : ℕ}

theorem ordinary_rule : Generalized.Leibniz (fun n => (D n:ℝ)) := by
  intro a b
  simp only [D_mul,Nat.cast_add,Nat.cast_mul,nsmul_eq_mul]
  ring

theorem slope_mul (hd : Generalized.Leibniz d) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    d (a*b) / (↑(a*b:ℕ):ℝ) = d a / a + d b / b := by
  rw [hd,Nat.cast_mul,nsmul_eq_mul,nsmul_eq_mul]
  field_simp

theorem at_one (hd : Generalized.Leibniz d) : d 1 = 0 := by
  have h := hd 1 1
  simp only [one_mul,one_smul] at h
  linarith

/-- The prime expansion with the normalization at arbitrary prime values. -/
theorem slope_sum (hd : Generalized.Leibniz d) (n : ℕ) :
    HasSum (fun i => (n.factorization (p i) : ℝ) * d (p i) / p i) (d n / n) := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp [at_one hd]
  | prime q hq =>
    let j := Nat.count Nat.Prime q
    have hj : p j = q := Nat.nth_count hq
    rw [show d q / q = (q.factorization (p j):ℝ)*d (p j) / p j by simp [hj,hq.factorization]]
    apply hasSum_single j
    · intro i hi
      have hne : p i ≠ q := fun he => hi (p_strict.injective (he.trans hj.symm))
      simp [hq.factorization,hne]
  | mul a b ha hb =>
    by_cases ha' : a = 0
    · simp [ha']
    by_cases hb' : b = 0
    · simp [hb']
    rw [slope_mul hd ha' hb']
    simpa only [Nat.factorization_mul ha' hb',add_apply,Nat.cast_add,
      add_mul,add_div] using ha.add hb

theorem slopes_factorial (hd : Generalized.Leibniz d) (N : ℕ) :
    total (fun n => d n/n) N = d N.factorial / N.factorial := by
  induction N with
  | zero => simp [total,at_one hd]
  | succ N ih =>
    unfold total at ih ⊢
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih,Nat.factorial_succ,slope_mul hd
      (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),add_comm]

theorem digit_identity (hq : q.Prime) (N : ℕ) :
    (q-1:ℝ) * (N.factorial.factorization q : ℝ) = N - ((Nat.digits q N).sum:ℝ) := by
  have h := Nat.sub_one_mul_factorization_factorial (n := N) hq
  have he := congrArg (Nat.cast : ℕ → ℝ) h
  rwa [Nat.cast_mul,Nat.cast_sub hq.one_le,Nat.cast_one,Nat.cast_sub (Nat.digit_sum_le _ _)] at he

theorem digit_weight (hq : q.Prime) (N : ℕ) :
    ((Nat.digits q N).sum:ℝ) * log q ≤
      (q-1:ℝ) * (2 * (1 + log N)) := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqp : (0:ℝ) < q := by linarith
  have hq1 : (0:ℝ) < q-1 := by linarith
  have hl := log_pos (show 1 < (q:ℝ) by linarith)
  by_cases hz : N = 0
  · simp [hz]
    exact hq.one_le
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hpos : (0:ℝ) < N := by linarith
  have hlog := log_nonneg hN
  rcases le_or_gt q N with h | h
  · have hs : (Nat.digits q N).sum ≤ (Nat.log q N+1)*(q-1) := by
      have ht := (Nat.digits q N).sum_le_length_nsmul (q-1) fun _ hd =>
        Nat.le_sub_one_of_lt (Nat.digits_lt_base hq.one_lt hd)
      rwa [Nat.length_digits q N hq.one_lt hz,smul_eq_mul] at ht
    have hd : ((Nat.digits q N).sum:ℝ) ≤ (↑(Nat.log q N)+1)*(q-1:ℝ) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hq.one_le,Nat.cast_one] using
        (Nat.cast_le.mpr hs : ((Nat.digits q N).sum:ℝ) ≤ _)
    have hle := log_le_log (pow_pos hqp (Nat.log q N))
      (by exact_mod_cast Nat.pow_log_le_self q hz : (q:ℝ)^Nat.log q N ≤ (N:ℝ))
    rw [log_pow] at hle
    have hl' := log_le_log hqp (show (q:ℝ) ≤ N by exact_mod_cast h)
    refine (mul_le_mul_of_nonneg_right hd hl.le).trans ?_
    rw [mul_comm _ ((q:ℝ)-1),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hq1.le
  have hd : ((Nat.digits q N).sum:ℝ) ≤ N := by exact_mod_cast Nat.digit_sum_le _ _
  have hnq : (N:ℝ) ≤ q := by exact_mod_cast h.le
  have hh := log_le_sub_one_of_pos (div_pos hqp hpos)
  rw [log_div hqp.ne' hpos.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hpos.le
  rw [mul_sub (N:ℝ) (_ / _),mul_div_cancel₀ _ hpos.ne'] at hh'
  refine (mul_le_mul_of_nonneg_right hd hl.le).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hnq hlog]

end ArithmeticDerivative.Summatory
