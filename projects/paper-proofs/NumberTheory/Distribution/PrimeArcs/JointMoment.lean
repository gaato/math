module

public import NumberTheory.Distribution.PrimeArcs.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential moment at two translates

For a finite set of odd primes, cap each valuation at an arbitrary depth.
At primes at least five the square of the local exponential weight has
bounded mean. At three, the smaller valuation is bounded by the valuation
of the difference of the translates. This keeps the estimate uniform in
the truncation and in the common step of the two affine forms.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Real
variable {N p d e : ℕ} {w : ℝ}

theorem cap_mono (h : e ≤ N) (p n : ℕ) : cap e p n ≤ cap N p n :=
  (le_cap ((cap_le ..).trans h)).mpr (cap_dvd ..)

/-- The geometric law of the valuation, with the tail placed at the cap. -/
theorem cap_moment (hp : 0 < p) (hd : p.Coprime d) (he : e ≤ N) (b : ℕ)
    (hw : 1 ≤ w) (hw' : w < p) :
    avg (p^N) (fun n => w ^ cap e p (d*n+b)) ≤ 1 + (w-1)/(p-w) := by
  have h (m : ℕ) (hm : m ≤ N) :
      w^m = 1 + (w-1)*∑ i ∈ range N, w^i * bit (i+1 ≤ m) := by
    rw [← sum_subset (f := fun i => w^i * bit (i+1 ≤ m)) (range_mono hm) (by
      intro i _ hi
      rw [bit_no (show ¬i+1 ≤ m by simp only [mem_range] at hi; omega),mul_zero])]
    rw [sum_congr rfl (g := fun i => w^i) (fun i hi => by
      rw [bit_yes (show i+1 ≤ m from mem_range.mp hi),mul_one])]
    linarith only [mul_geom_sum w m]
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hn : (0:ℝ) < p := by positivity
  have hq := (div_lt_one hn).mpr hw'
  apply le_trans (avg_mono (P := p^N) (g := fun n => w ^ cap N p (d*n+b))
    fun n => pow_le_pow_right₀ hw (cap_mono he _ _))
  simp_rw [fun n => h _ (cap_le N p (d*n+b))]
  rw [avg_add,avg_const (by positivity),mul_avg,avg_sum]
  have hs : (∑ i ∈ range N, avg (p^N) (fun n => w^i * bit (i+1 ≤ cap N p (d*n+b)))) =
      (∑ i ∈ range N, (w/p)^i)/(p:ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_avg,avg_level hp hd (show i+1 ≤ N from mem_range.mp hi),pow_succ,div_pow]
    ring
  rw [hs]
  have hsum : (∑ i ∈ range N, (w/p)^i) ≤ 1/(1-w/p) := by
    rw [le_div_iff₀ (sub_pos.mpr hq),geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  gcongr
  calc
    _ ≤ (w-1) * (1/(1-w/p)/p) := by gcongr
    _ = _ := by
      rw [← div_mul_eq_div_div, sub_mul (1:ℝ) (w/p), one_mul, div_mul_cancel₀ _ hn.ne', ← mul_div_assoc,
        mul_one]

private theorem square_factor (hp : 5 ≤ p) :
    let w := exp (log 256 / p)
    1 ≤ w ∧ w < p ∧ (w-1)/(p-w) ≤ 1275/(p:ℝ)^2 := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hn : 0 < (p:ℝ) := by linarith
  let w := exp (log 256 / p)
  have hw : 1 ≤ w := one_le_exp (div_nonneg (log_nonneg (by norm_num)) hn.le)
  have hpow : w^p = 256 := by
    unfold w
    rw [← exp_natCast_mul,mul_div_cancel₀ _ hn.ne',exp_log (by norm_num)]
  have hw' : w ≤ 4 := by
    by_contra! h
    linarith only [pow_lt_pow_left₀ h (by norm_num) (by decide : (5:ℕ) ≠ 0),
      (pow_le_pow_right₀ hw hp).trans_eq hpow]
  have hw'' : w < p := by linarith
  have h := one_add_mul_le_pow (show -2 ≤ w-1 by linarith) p
  rw [show 1+(w-1)=w by ring,hpow] at h
  refine ⟨hw,hw'',?_⟩
  change (w-1)/(p-w) ≤ _
  rw [div_le_div_iff₀ (sub_pos.mpr hw'') (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hn.le, hp', hw']

def jointFactor (e p d b c n : ℕ) :=
  exp (log 16 * ((cap e p (d*n+b):ℝ)/p + (cap e p (d*n+c):ℝ)/p))

theorem joint_large (hp : 5 ≤ p) (hd : p.Coprime d) (he : e ≤ N) (b c : ℕ) :
    avg (p^N) (jointFactor e p d b c) ≤ 1 + 1275/(p:ℝ)^2 := by
  let f (b n : ℕ) := exp (log 16 * ((cap e p (d*n+b):ℝ)/p))
  have h (b : ℕ) : avg (p^N) (fun n => f b n ^ 2) ≤ 1 + 1275/(p:ℝ)^2 := by
    obtain ⟨hw,hw',hu⟩ := square_factor hp
    refine le_trans ?_ (add_le_add_right hu 1)
    refine le_trans ?_ (cap_moment (by omega : 0 < p) hd he b hw hw')
    apply le_of_eq
    apply congrArg (avg (p^N))
    funext n
    unfold f
    rw [← exp_natCast_mul,← exp_natCast_mul,show (256:ℝ) = 16^2 by norm_num,log_pow]
    congr 1
    push_cast
    ring
  have hs (n : ℕ) :
      jointFactor e p d b c n ≤ (f b n ^ 2 + f c n ^ 2)/2 := by
    rw [jointFactor,mul_add,exp_add]
    change f b n * f c n ≤ _
    nlinarith only [sq_nonneg (f b n - f c n)]
  apply le_trans (avg_mono (P := p^N) hs)
  simp only [div_eq_mul_inv (b := (2:ℝ)),avg_mul,avg_add]
  linarith only [h b,h c]

private theorem three_single (hd : Nat.Coprime 3 d) (he : e ≤ N) (b : ℕ) :
    avg (3^N) (fun n => exp (log 16 * ((cap e 3 (d*n+b):ℝ)/3))) ≤ 6 := by
  let w := exp (log 16 / 3)
  have hw : 1 ≤ w := one_le_exp (div_nonneg (log_nonneg (by norm_num)) (by norm_num))
  have hw' : w ≤ 8/3 := by
    have h : w^3 = 16 := by
      unfold w
      rw [← exp_natCast_mul,show ((↑(3:ℕ):ℝ)*(log 16/3)) = log 16 by push_cast; ring,
        exp_log (by norm_num)]
    by_contra! ht
    linarith only [pow_lt_pow_left₀ ht (by norm_num) (by decide : (3:ℕ) ≠ 0),h]
  have hu : w < ↑(3:ℕ) := by push_cast; linarith
  refine le_trans ?_ ((cap_moment (by decide : 0 < 3) hd he b hw hu).trans ?_)
  · apply le_of_eq
    apply congrArg (avg (3^N))
    funext n
    unfold w
    rw [← exp_natCast_mul]
    congr 1
    ring
  · push_cast
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < 3-w)]
    linarith

theorem joint_three (hd : Nat.Coprime 3 d) (he : e ≤ N) (b c l : ℕ)
    (hl : ∀ i, b ≡ c [MOD 3^i] → i ≤ l) :
    avg (3^N) (jointFactor e 3 d b c) ≤ 12 * exp (log 16 * (l/3:ℝ)) := by
  let f (b n : ℕ) := exp (log 16 * ((cap e 3 (d*n+b):ℝ)/3))
  have ht (n) :
      jointFactor e 3 d b c n ≤ (f b n + f c n) * exp (log 16 * (l/3:ℝ)) := by
    let i := cap e 3 (d*n+b)
    let j := cap e 3 (d*n+c)
    have hm : min i j ≤ l := by
      have hi : 3^min i j ∣ d*n+b :=
        (Nat.pow_dvd_pow _ (min_le_left ..)).trans (cap_dvd ..)
      have hj : 3^min i j ∣ d*n+c :=
        (Nat.pow_dvd_pow _ (min_le_right ..)).trans (cap_dvd ..)
      exact hl _ (Nat.ModEq.add_left_cancel' (d*n)
        ((Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm))
    have hlog : 0 < log 16 := log_pos (by norm_num)
    change exp (log 16 * ((i:ℝ)/↑(3:ℕ) + (j:ℝ)/↑(3:ℕ))) ≤
      (exp (log 16 * (i/3:ℝ)) + exp (log 16 * (j/3:ℝ))) * _
    push_cast
    rw [add_mul,← exp_add,← exp_add]
    rcases le_total i j with h|h
    · refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
      rw [exp_le_exp,← mul_add,add_comm ((i:ℝ)/3)]
      rw [min_eq_left h] at hm
      gcongr
    · refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
      rw [exp_le_exp,← mul_add]
      rw [min_eq_right h] at hm
      gcongr
  apply le_trans (avg_mono (P := 3^N) ht)
  rw [avg_mul,avg_add]
  exact mul_le_mul_of_nonneg_right ((add_le_add (three_single hd he b)
    (three_single hd he c)).trans (by norm_num)) (exp_pos _).le

end NumberTheory.Distribution.PrimeArcs
