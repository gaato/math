module

public import NumberTheory.Distribution.Density
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded mean after omitting two

For a completely multiplicative weight the factor at a prime p can be
added by a recurrence on multiples of p. A summable upper bound on the
relative increases of the mean gives a uniform estimate at every cutoff.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Real

variable {p : ℕ} {A D : ℝ}

/-- Truncated product of prime weights, starting at the odd primes. -/
def oddWeight (f : ℕ → ℝ) (p n : ℕ) :=
  ∏ q ∈ Ico 3 p, f q ^ n.factorization q

private theorem step_total {f : ℕ → ℝ} (hp : p.Prime) (h₃ : 3 ≤ p) (N : ℕ) :
    total (oddWeight f (p+1)) N - total (oddWeight f p) N =
      f p * total (oddWeight f (p+1)) ⌊(N:ℝ)/p⌋₊ - total (oddWeight f p) ⌊(N:ℝ)/p⌋₊ := by
  have h (i : ℕ) (hi : 0 < i) : oddWeight f p (i*p) = oddWeight f p i := by
    refine prod_congr rfl fun q hq => ?_
    rw [Nat.factorization_mul hi.ne' hp.ne_zero, add_apply, hp.factorization,
      Finsupp.single_apply, ite_eq_right (mem_Ico.mp hq).2.ne, add_zero]
  have hs (i : ℕ) : oddWeight f (p+1) i = oddWeight f p i * f p ^ i.factorization p :=
    prod_Ico_succ_top h₃ _
  unfold total
  rw [← sum_sub_distrib, ← sum_filter_of_ne (p := fun n => p ∣ n) (by
    intro n _ hne
    by_contra hn
    apply hne
    rw [hs, Nat.factorization_eq_zero_of_not_dvd hn, pow_zero, mul_one, sub_self]),
    sum_multiples hp.pos, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ioc.mp hi).1
  rw [hs, hs, h i hi', Nat.factorization_mul hi'.ne' hp.ne_zero, add_apply,
    hp.factorization, Finsupp.single_eq_same, pow_succ]
  ring

private theorem step_bound {f : ℕ → ℝ} (hp : p.Prime) (h₃ : 3 ≤ p)
    (hw : 1 ≤ f p) (hD : 0 ≤ D)
    (hcost : (f p - 1)*A + f p*D ≤ p*D)
    (h : ∀ N, total (oddWeight f p) N ≤ A*N) (N : ℕ) :
    total (oddWeight f (p+1)) N - total (oddWeight f p) N ≤ D*N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 0 with rfl|hn
    · simp [total]
    let M := ⌊(N:ℝ)/p⌋₊
    have hn' : 0 < (N:ℝ) := by positivity
    have hm : M < N := (Nat.floor_lt (by positivity)).mpr
      (div_lt_self hn' (by exact_mod_cast hp.one_lt))
    have hM : (M:ℝ)*p ≤ N := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    rw [step_total hp h₃]
    change f p * total (oddWeight f (p+1)) M - total (oddWeight f p) M ≤ _
    linarith only [mul_le_mul_of_nonneg_left (ih M hm) (zero_le_one.trans hw),
      mul_le_mul_of_nonneg_left (h M) (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg M), mul_le_mul_of_nonneg_left hM hD]

/-- Any summable allowance for the relative increase at each new prime
gives bounded means, uniformly in the cutoff and sample size. -/
theorem oddWeight_bound {f b : ℕ → ℝ} (hb : Summable b) (hb₀ : ∀ p, 0 ≤ b p)
    (h : ∀ p : ℕ, p.Prime → 3 ≤ p →
      1 ≤ f p ∧ (f p - 1) + f p * b p ≤ p * b p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 3 ≤ p → ∀ N, total (oddWeight f p) N ≤ C*N := by
  let A (p : ℕ) := exp (∑ i ∈ Ico 3 p, b i)
  have ha (p : ℕ) (hp : 3 ≤ p) : ∀ N, total (oddWeight f p) N ≤ A p*N := by
    induction p, hp using Nat.le_induction with
    | base => intro N; simp [A,total,oddWeight]
    | succ p hp ih =>
      intro N
      have hpos : 0 < A p := exp_pos _
      have he : A p * (b p + 1) ≤ A (p+1) := by
        unfold A
        rw [sum_Ico_succ_top hp,exp_add]
        exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N))
      by_cases hq : p.Prime
      · obtain ⟨hw,hcost⟩ := h p hq hp
        have hstep := step_bound hq hp hw (mul_nonneg hpos.le (hb₀ p))
          (by linarith only [mul_le_mul_of_nonneg_left hcost hpos.le]) ih N
        linarith only [ih N,hstep]
      have heq : oddWeight f (p+1) = oddWeight f p := by
        funext n
        simp [oddWeight,prod_Ico_succ_top hp,Nat.factorization_eq_zero_of_not_prime n hq]
      rw [heq]
      exact (ih N).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hpos.le (le_add_of_nonneg_left (hb₀ p))) (by positivity))
  refine ⟨exp (∑' i, b i),one_le_exp (tsum_nonneg hb₀),fun p hp N => (ha p hp N).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (hb.sum_le_tsum _ (fun i _ => hb₀ i))) (by positivity)

/-- A weight doubling at two may have infinite mean. A bounded second
moment on odd inputs still controls its upper tail with exponent one. -/
theorem dyadic_tail {f : ℕ → ℝ} {C : ℝ} (hC : 2 ≤ C)
    (hd : ∀ n, 0 < n → f (n*2) = 2*f n)
    (ho : ∀ N, (∑ i ∈ Ioc 0 N with ¬2 ∣ i, (f i)^2) ≤ C*N) (N : ℕ) {T : ℝ} (ht : 0 < T) :
    T * total (fun i => bit (T ≤ f i)) N ≤ 2*C*N := by
  have htot (N : ℕ) (T : ℝ) : total (fun i => bit (T ≤ f i)) N ≤ N := by
    simpa [total] using sum_le_sum (s := Ioc 0 N) fun i _ => bit_le (T ≤ f i)
  have hc : 0 < C := by linarith
  by_cases h : T < 1
  · exact (mul_le_mul_of_nonneg_left (htot N T) ht.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : T ≤ 2*C) (by positivity))
  suffices T^2 * total (fun i => bit (T ≤ f i)) N ≤ C*(2*T-1)*N by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [this,mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N)]
  replace h := le_of_not_gt h
  clear ht
  induction N using Nat.strong_induction_on generalizing T with
  | ind N ih =>
    rcases eq_or_ne N 0 with rfl|hn
    · simp [total]
    rcases le_or_gt T 2 with he|he
    · refine (mul_le_mul_of_nonneg_left (htot N T) (sq_nonneg T)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
      nlinarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ 2*T-1 by linarith)]
    let M := ⌊(N:ℝ)/(2:ℕ)⌋₊
    have hm : M < N := (Nat.floor_lt (by positivity)).mpr (div_lt_self (by positivity) (by norm_num))
    have hm' : (M:ℝ)*2 ≤ N := by
      simpa [M] using (le_div_iff₀ (show (0:ℝ) < (2:ℕ) by norm_num)).mp
        (Nat.floor_le (show (0:ℝ) ≤ (N:ℝ)/(2:ℕ) by positivity))
    have ht := ih M hm (T := T/2) (by linarith)
    have ht' : (∑ i ∈ Ioc 0 N with 2 ∣ i, bit (T ≤ f i)) =
        total (fun i => bit (T/2 ≤ f i)) M := by
      rw [sum_multiples (by decide : 0 < 2)]
      refine sum_congr rfl fun i hi => ?_
      simp only [hd i (mem_Ioc.mp hi).1,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm (f i)]
    have hu : T^2 * (∑ i ∈ Ioc 0 N with ¬2 ∣ i, bit (T ≤ f i)) ≤ C*N := by
      rw [mul_sum]
      apply le_trans _ (ho N)
      refine sum_le_sum fun i _ => ?_
      by_cases hti : T ≤ f i
      · rw [bit_yes hti,mul_one]
        exact pow_le_pow_left₀ (by linarith) hti 2
      rw [bit_no hti,mul_zero]
      exact sq_nonneg _
    rw [total,← sum_filter_add_sum_filter_not _ (fun n => 2 ∣ n),ht']
    linarith only [ht,hu,mul_le_mul_of_nonneg_left hm' (mul_nonneg hc.le
      (show 0 ≤ T-1 by linarith))]

/-- Add dyadic blocks of order N^b without losing a logarithm. -/
theorem total_of_blocks {f : ℕ → ℝ} {b A : ℝ} (hb : 0 < b) (ha : 0 < A)
    (h : ∀ N : ℕ, 0 < N → (∑ n ∈ Ioc (N/2) N, f n) ≤ A*(N:ℝ)^b) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, total f N ≤ C*(N:ℝ)^b := by
  have h₂ := one_lt_rpow (show (1:ℝ)<2 by norm_num) hb
  let C := A * 2^b / (2^b-1)
  have hd : 0 < (2:ℝ)^b - 1 := sub_pos.mpr h₂
  have hc : 0 < C := by unfold C; positivity
  have he : C / 2^b + A = C := by
    unfold C
    field_simp
    ring
  refine ⟨C,hc,fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 0 with rfl|hn
    · simp [total,zero_rpow hb.ne']
    have hn' := Nat.pos_of_ne_zero hn
    have hm := Nat.div_lt_self hn' (by decide : 1 < 2)
    have hm' : ((N/2 : ℕ):ℝ) ≤ (N:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self N 2
    have ht := (ih _ hm).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hm' hb.le) hc.le)
    rw [total,← sum_Ioc_consecutive _ (Nat.zero_le _) hm.le]
    refine (add_le_add ht (h N hn')).trans_eq ?_
    rw [div_rpow (by positivity) (by norm_num)]
    calc
      _ = (C / 2^b + A) * (N:ℝ)^b := by ring
      _ = _ := by rw [he]

end NumberTheory.Distribution
