module

public import ArithmeticDerivative.Summatory.Correlation
public import ArithmeticDerivative.Summatory.Estimate

/-!
# Sharp order of the correlation error
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Correlations
open Finset Filter Topology Real Generalized

open Asymptotics

theorem lower_slope {q k n : ℕ} (hq : q.Prime) (hn : 0 < n) (hd : q^k ∣ n) :
    (k:ℝ) / q ≤ (L n:ℝ) := by
  have he := (hq.pow_dvd_iff_le_factorization hn.ne').mp hd
  have hu : (k:ℚ) / q ≤ L n := by
    unfold L Finsupp.sum
    by_cases h : q ∈ n.factorization.support
    · exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity))
        (single_le_sum (f := fun r => (n.factorization r:ℚ) / r) (fun _ _ => by positivity) h)
    rw [Finsupp.notMem_support_iff.mp h] at he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div]
    exact sum_nonneg fun _ _ => by positivity
  simpa using (Rat.cast_le (K := ℝ)).mpr hu

/-- Two different primes give simultaneous large values for any prescribed shift. -/
theorem peaks (k h : ℕ) :
    ∃ n : ℕ, 2^k ≤ n ∧ n ≤ 6^k ∧ (k:ℝ)^2 / 6 ≤ (L n:ℝ) * (L (n+h):ℝ) := by
  obtain ⟨r,hr,he⟩ := NumberTheory.linear_residue (by positivity : 0 < 3^k)
    ((by decide : Nat.Coprime 3 2).pow k k) h
  let t := if r = 0 then 3^k else r
  have ht : 0 < t ∧ t ≤ 3^k ∧ t % 3^k = r := by
    by_cases hz : r = 0
    · simp [t,hz]
    simp [t,hz,Nat.mod_eq_of_lt hr,hr.le,Nat.pos_of_ne_zero hz]
  let n := 2^k * t
  have hn : 0 < n := mul_pos (by positivity) ht.1
  have hu : n ≤ 6^k := by
    rw [show 6 = 2*3 by decide,mul_pow]
    exact Nat.mul_le_mul_left _ ht.2.1
  refine ⟨n,Nat.le_mul_of_pos_right _ ht.1,hu,?_⟩
  have hx : 3^k ∣ n+h := by rw [add_comm]; exact (he t).mpr ht.2.2
  have ha := lower_slope Nat.prime_two hn (show 2^k ∣ n from dvd_mul_right _ _)
  have hb := lower_slope Nat.prime_three (by omega : 0 < n+h) hx
  norm_num at ha hb
  exact le_trans (by ring_nf; exact le_rfl : (k:ℝ)^2/6 ≤ k/2 * (k/3:ℝ))
    (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))

def discrepancy (h N : ℕ) := correlation h N - N * coefficient h

theorem correlation_large (h : ℕ) {c : ℝ} (hc : 0 ≤ c) (hl : 2*c*(log 6)^2 < 1/6) :
    ∃ᶠ N : ℕ in atTop, c * (log N)^2 < |discrepancy h N| := by
  rw [frequently_atTop]
  intro a
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (sub_pos.mpr hl)).eventually (eventually_gt_atTop (coefficient h))
  obtain ⟨k,hk,hk'⟩ := (ht.and
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_gt_atTop a))).exists
  obtain ⟨n,hn,hu,hv⟩ := peaks k h
  have hn' : a < n := hk'.trans_le hn
  have hn₀ : 0 < n := by omega
  have step : (L n:ℝ) * (L (n+h):ℝ) =
      discrepancy h n - discrepancy h (n-1) + coefficient h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
    simp only [discrepancy,correlation,total_succ,Nat.succ_sub_one,Nat.cast_succ]
    ring
  have hlt : 2*c*((k:ℝ)*log 6)^2 + coefficient h < (k:ℝ)^2/6 := by
    have hs : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) k)
    linarith only [lt_of_lt_of_le hk (mul_le_mul_of_nonneg_right hs (sub_pos.mpr hl).le)]
  by_contra! hh
  have bound (m : ℕ) (hm : a ≤ m) (he : m ≤ n) :
      |discrepancy h m| ≤ c * ((k:ℝ)*log 6)^2 := by
    have ht := log_nat_mono (he.trans hu)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at ht
    exact (hh m hm).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nat_nonneg m) ht _) hc)
  have ht' := (abs_sub _ _).trans (add_le_add (bound n hn'.le le_rfl)
    (bound (n-1) (by omega) (Nat.sub_le _ _)))
  linarith only [step,hv,hlt,le_trans (le_abs_self _) ht']

theorem correlation_sharp (h : ℕ) :
    discrepancy h =O[atTop] (fun N : ℕ => (log N)^2) ∧
    ¬discrepancy h =o[atTop] (fun N : ℕ => (log N)^2) := by
  constructor
  · apply correlation_bigO (h := fun _ => h) (a := 2)
    filter_upwards [eventually_ge_atTop h,eventually_ge_atTop 2] with N hl hn
    nlinarith
  intro he
  let c := 1 / (24 * (log 6)^2)
  have hlog : 0 < log 6 := log_pos (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  have hl : 2*c*(log 6)^2 < 1/6 := by unfold c; field_simp; norm_num
  obtain ⟨N,hgt,hle⟩ := ((correlation_large h hc.le hl).and_eventually (he.bound hc)).exists
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log N))] at hle
  exact hgt.not_ge hle

end ArithmeticDerivative.Summatory
