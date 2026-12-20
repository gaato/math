module

public import ArithmeticDerivative.Concentration.Ordering
public import ArithmeticDerivative.Concentration.Progressions

/-!
# Positive density of values near prescribed real numbers
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns
open NumberTheory.Distribution
open Finset Filter
open scoped Topology

/-- For each accuracy one can concentrate the values along an
arithmetic progression using absolute mean error. -/
def Attains (f : ℕ → ℝ) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d b : ℕ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
    ∑ n ∈ Ioc 0 N, |f (d*n+b) - z| < N*ε

variable {f : ℕ → ℝ} {z x y ε : ℝ}

theorem Attains.density_pos {P : ℕ → Prop} {v η : ℝ} (hz : Attains f z) (hP : Density P v)
    (he : 0 < η) (hcover : ∀ n, |f n-z| < η → P n) : 0 < v := by
  obtain ⟨d,b,hd,ht⟩ := hz (η/2) (half_pos he)
  have hlim := (density_iff_mean.mp hP).comp
    (tendsto_atTop_mono (f := id) (g := fun N : ℕ => (d+b)*N)
      (fun N => Nat.le_mul_of_pos_left N (by omega)) tendsto_id)
  have hp : (0:ℝ) < d+b := by positivity
  refine lt_of_lt_of_le (show (0:ℝ) < 1/(2*(d+b:ℝ)) by positivity)
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_)
  filter_upwards [ht,eventually_gt_atTop 0] with N ht hn
  have hl (n : ℕ) : η * (1 - bit (P (d*n+b))) ≤ |f (d*n+b) - z| := by
    by_cases h : P (d*n+b)
    · rw [bit_yes h,sub_self,mul_zero]
      exact abs_nonneg _
    rw [bit_no h,sub_zero,mul_one]
    exact le_of_not_gt (mt (hcover _) h)
  have hc := (sum_le_sum (s := Ioc 0 N) (fun n _ => hl n)).trans_lt ht
  rw [← mul_sum,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one] at hc
  have hh : (N:ℝ)/2 ≤ ∑ i ∈ Ioc 0 ((d+b)*N), bit (P i) := by
    refine le_trans ?_ (sum_le_sum_of_injOn (fun n => d*n+b) (s := Ioc 0 N)
      (f := fun n => bit (P (d*n+b))) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => bit_nonneg _))
    · exact (mul_le_mul_iff_right₀ he).mp (by linarith only [hc])
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by positivity,by nlinarith⟩
  rw [Function.comp_apply,mean,total,Nat.cast_mul,Nat.cast_add]
  field_simp
  linarith only [hh]

theorem Attains.positive (hz : Attains f z) (hf : HasLaw f) (hx : x < z) (hy : z < y) :
    cdf f x < cdf f y := by
  let η := min (z-x) (y-z)
  have he : 0 < η := lt_min (by linarith) (by linarith)
  apply sub_pos.mp
  apply hz.density_pos (hf.interval (hx.trans hy).le) he
  intro n hn
  rw [abs_lt] at hn
  constructor <;> linarith only [hn,show η ≤ z-x from min_le_left ..,
    show η ≤ y-z from min_le_right ..]

theorem L_nonneg (n : ℕ) : 0 ≤ (L n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact nonneg_of_mul_nonneg_right (by rw [← D_real]; positivity)
    (show (0:ℝ) < n by positivity)

theorem approximate_power (M : ℕ) (hz : 0 ≤ z) (he : 0 < ε) :
    ∃ q e : ℕ, q.Prime ∧ M < q ∧ |(L (q^e):ℝ) - z| < ε := by
  obtain ⟨T,hT⟩ := exists_nat_gt (1/ε)
  obtain ⟨q,hq,hr⟩ := Nat.exists_infinite_primes (max T (M+1))
  have hp := hr.pos
  have hv : 1/ε < (q:ℝ) := hT.trans_le (by exact_mod_cast (le_max_left ..).trans hq)
  let e := ⌊z*q⌋₊
  have heq (k : ℕ) : (L (q^k):ℝ) = k/(q:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,L_mul (by positivity) hr.ne_zero,L_prime hr,Rat.cast_add,ih]
      push_cast
      ring
  refine ⟨q,e,hr,by omega,?_⟩
  rw [heq,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ (by positivity),sub_lt_iff_lt_add,
    div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ he] at hv
  unfold e
  constructor <;> nlinarith [Nat.floor_le (by positivity : 0 ≤ z*(q:ℝ)),Nat.lt_floor_add_one (z*q)]

theorem slope_attains (hz : 0 ≤ z) : Attains (fun n => (L n:ℝ)) z := by
  intro ε he
  obtain ⟨q,e,hq,_,hw⟩ := approximate_power 0 hz (half_pos he)
  have hp := hq.pos
  obtain ⟨B,hB,h⟩ := small_progressions (half_pos he)
  refine ⟨q^e*B,q^e,by positivity,?_⟩
  filter_upwards [h B hB (dvd_refl B) 1 (Nat.coprime_one_right B)] with N ht
  have hl (n : ℕ) :
      |(L (q^e*B*n+q^e):ℝ) - z| ≤ (L (B*n+1):ℝ) + ε/2 := by
    rw [show q^e*B*n+q^e = q^e*(B*n+1) by ring,L_mul (by positivity) (by positivity),Rat.cast_add]
    rw [abs_le]
    rw [abs_lt] at hw
    constructor <;> linarith [L_nonneg (B*n+1)]
  refine (sum_le_sum fun n _ => hl n).trans_lt ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith only [ht]

/-- No positive interval is missed by the limiting distribution. -/
theorem slope_support : StrictMonoOn (cdf (fun n => (L n:ℝ))) (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  exact (slope_attains (z := (x+y)/2) (by linarith)).positive slope_law (by linarith) (by linarith)

end ArithmeticDerivative.Concentration
