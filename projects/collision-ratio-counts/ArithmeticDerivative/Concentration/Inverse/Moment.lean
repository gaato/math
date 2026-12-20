module

public import ArithmeticDerivative.Basic
public import NumberTheory.Distribution.MultiplicativeTail
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tail of the exponential of the logarithmic derivative

On odd inputs the weight 4^L has bounded second moment since
16^(1/p) < p at every odd prime. At two, the weight doubles exactly.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution Finset Real

/-- Exponentiating turns the exceptional prime two into a doubling law. -/
def slopeWeight (n : ℕ) := exp (log 4 * (L n:ℝ))

private def factor (p : ℕ) := exp (log 16 / p)

private theorem prime_cost (p : ℕ) (hp : 3 ≤ p) :
    1 ≤ factor p ∧ (factor p - 1) + factor p * (135 / (p:ℝ)^2) ≤ p * (135 / (p:ℝ)^2) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hn : 0 < (p:ℝ) := by linarith
  have hl := log_pos (show (1:ℝ) < 16 by norm_num)
  have hw : 1 ≤ factor p := one_le_exp (by positivity)
  have hpow : factor p ^ p = 16 := by
    rw [factor,← exp_natCast_mul,mul_div_cancel₀ _ hn.ne',exp_log (by norm_num)]
  have hh : factor p ≤ 8/3 := by
    by_contra! he
    have hlt := pow_lt_pow_left₀ he (by norm_num) (by decide : (3:ℕ) ≠ 0)
    have hle := (pow_le_pow_right₀ hw hp).trans_eq hpow
    linarith
  have hb := one_add_mul_le_pow (show -2 ≤ factor p - 1 by linarith) p
  rw [show 1 + (factor p-1) = factor p by ring,hpow] at hb
  refine ⟨hw,?_⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb hn.le,hh,hp']

private theorem weight_sq {N n : ℕ} (hn : n ∈ Ioc 0 N) (ho : ¬2 ∣ n) :
    slopeWeight n ^ 2 = oddWeight factor (N+3) n := by
  have he : (L n:ℝ) = ∑ p ∈ Ico 3 (N+3), (n.factorization p:ℝ) / p := by
    rw [L,Finsupp.sum,Nat.support_factorization]
    push_cast
    apply sum_subset
    · intro p hp
      have ht := (Nat.prime_of_mem_primeFactors hp).two_le
      have hne : p ≠ 2 := by rintro rfl; exact ho (Nat.mem_primeFactors.mp hp).2.1
      have := (Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hn).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    intro p _ hp
    have hz : n.factorization p = 0 := by
      by_contra h
      obtain ⟨hq,hd,hn⟩ := (by simpa only [Nat.factorization_eq_zero_iff, not_or, not_not, ne_eq] using h : p.Prime ∧ p ∣ n ∧ n ≠ 0)
      exact hp (Nat.mem_primeFactors.mpr ⟨hq,hd,hn⟩)
    simp [hz]
  rw [slopeWeight,he,← exp_natCast_mul,← mul_assoc,mul_sum,exp_sum,oddWeight]
  refine prod_congr rfl fun p _ => ?_
  rw [factor,← exp_natCast_mul,show (16:ℝ) = 4^2 by norm_num,log_pow]
  congr 1
  ring

/-- Finite-sample second moment on odd inputs. -/
theorem odd_moment :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ N, (∑ n ∈ Ioc 0 N with ¬2 ∣ n, slopeWeight n ^ 2) ≤ C*N := by
  have hs : Summable (fun p : ℕ => 135 / (p:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 135)
  obtain ⟨C,hC,h⟩ := oddWeight_bound (f := factor) hs (fun _ => by positivity)
    (fun p _ hp => prime_cost p hp)
  refine ⟨C+1,by linarith,fun N => ?_⟩
  rw [sum_congr rfl (g := oddWeight factor (N+3)) fun n hn =>
    weight_sq (mem_filter.mp hn).1 (mem_filter.mp hn).2]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans
    ((h (N+3) (by omega) N).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)))
  exact fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg (exp_pos _).le _

theorem weight_double (n : ℕ) (hn : 0 < n) : slopeWeight (n*2) = 2*slopeWeight n := by
  rw [slopeWeight,slopeWeight,L_mul hn.ne' (by decide),L_prime Nat.prime_two,
    Rat.cast_add, mul_add,exp_add,mul_comm]
  push_cast
  rw [show log 4 * (1 / 2) = log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]; ring,exp_log (by norm_num)]

/-- Uniform tail, including every power of two. -/
theorem weight_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {T : ℝ}, 0 < T →
      T * total (fun n => bit (T ≤ slopeWeight n)) N ≤ C*N := by
  obtain ⟨C,hC,h⟩ := odd_moment
  exact ⟨2*C,by linarith,fun N _ ht => dyadic_tail hC weight_double h N ht⟩

end ArithmeticDerivative.Collision.Ordinary
