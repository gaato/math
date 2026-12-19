module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Criteria
public import ArithmeticDerivative.Dynamics.Windows
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least and unbounded collision gaps subject to a modulus

Every gap with integral slope divisible by m contains stableMod m.
The remaining factors can be chosen freely at the residual slope.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real

variable {n m c d K : ℕ} {ε : ℝ}

/-- Units of slope forced by the modulus. The exponent of each prime
p in m is rounded up to a multiple of p in stableMod m. -/
def required (m : ℕ) := D (stableMod m) / stableMod m

theorem required_one : required 1 = 0 := by
  simp [required,stableMod]

theorem slope_stable (hm : 0 < m) : slope rule (stableMod m) = required m :=
  (integral_iff (stableMod_pos m)).mpr (Nat.mul_div_cancel' (stableMod_dvd_D hm.ne')).symm

theorem multiple_iff (hm : 0 < m) (hc : 0 < c) :
    m ∣ c ∧ slope rule c = (d:ℝ) ↔
      required m ≤ d ∧ ∃ j : ℕ, 0 < j ∧ c = stableMod m * j ∧
        slope rule j = ↑(d - required m) := by
  constructor
  · rintro ⟨hmc,hs⟩
    have hv : c ∣ D c := ⟨d,(integral_iff hc).mp hs⟩
    obtain ⟨j,rfl⟩ := (stableMod_dvd_iff hm.ne' hv).mpr hmc
    have hj := Nat.pos_of_mul_pos_left hc
    rw [ordinary_rule.slope_mul (stableMod_pos m) hj,slope_stable hm] at hs
    have hd : required m ≤ d := by
      exact_mod_cast (le_add_of_nonneg_right (slope_nonneg j)).trans_eq hs
    exact ⟨hd,j,hj,rfl,by rw [Nat.cast_sub hd]; linarith⟩
  rintro ⟨hd,j,hj,rfl,hs⟩
  refine ⟨dvd_mul_of_dvd_left (dvd_stableMod hm.ne') _,?_⟩
  rw [ordinary_rule.slope_mul (stableMod_pos m) hj,slope_stable hm,hs,Nat.cast_sub hd]
  ring

theorem slope_zero (hc : 0 < c) (hs : slope rule c = 0) : c = 1 := by
  have h : D c = c*0 := (integral_iff hc).mp (by simpa using hs)
  rw [mul_zero,D_eq_zero_iff] at h
  omega

theorem unique_multiple (hm : 0 < m) (hc : 0 < c) (hmc : m ∣ c)
    (hs : slope rule c = required m) : c = stableMod m := by
  obtain ⟨_,j,hj,rfl,hsj⟩ := (multiple_iff hm hc).mp ⟨hmc,hs⟩
  rw [slope_zero hj (by simpa using hsj),mul_one]

/-- For prescribed slope d the least positive multiple of m is
stableMod m times a power of four. If the forced units exceed d
there are no such gaps. -/
theorem minimum_multiple (hm : 0 < m) (hd : required m ≤ d) :
    IsLeast {c : ℕ | 0 < c ∧ m ∣ c ∧ slope rule c = d}
      (stableMod m * 4^(d-required m)) := by
  have hw := stableMod_pos m
  have hv : 0 < stableMod m * 4^(d-required m) := by positivity
  refine ⟨⟨hv,(multiple_iff hm hv).mpr ⟨hd,_,by positivity,rfl,slope_four _⟩⟩,?_⟩
  rintro c ⟨hc,h⟩
  obtain ⟨_,j,hj,rfl,hs⟩ := (multiple_iff hm hc).mp h
  apply Nat.mul_le_mul_left
  have hl := slope_le_log hj
  rw [hs] at hl
  have hx : log (↑(4^(d-required m) : ℕ) : ℝ) ≤ log j := by
    apply (mul_le_mul_iff_right₀ topRate_pos).mp
    rwa [log_four_pow, mul_left_comm, topRate_log, mul_one]
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hx

/-- Positive residual slope allows arbitrarily large gaps, even at a
fixed reduced pair and a fixed modulus. -/
theorem unbounded_multiple (hm : 0 < m) (hd : required m < d) (y : ℝ) :
    ∃ c : ℕ, 0 < c ∧ m ∣ c ∧ slope rule c = d ∧ y < log c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp y)
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes N
  have hp' := h.pos
  let j := (p^p)^(d-required m)
  have hj : 0 < j := by unfold j; positivity
  have hs : slope rule j = ↑(d-required m) := by
    unfold j
    rw [ordinary_rule.slope_pow (by positivity),slope_self hp',D_prime h,Nat.cast_one,mul_one]
  have hw := stableMod_pos m
  have hc := Nat.mul_pos hw hj
  have hpc : p ≤ stableMod m * j :=
    (Nat.le_self_pow hp'.ne' p).trans ((Nat.le_self_pow (by omega : d-required m ≠ 0) (p^p)).trans
      (Nat.le_mul_of_pos_left j hw))
  have ⟨hm',hs'⟩ := (multiple_iff hm hc).mpr ⟨hd.le,j,hj,rfl,hs⟩
  exact ⟨_,hc,hm',hs',(lt_log_iff_exp_lt (by positivity)).mpr
    (hN.trans_le (by exact_mod_cast hp.trans hpc))⟩

theorem zero_of_free (hm : 0 < m) (hn : K+1 < n) (he : 0 < ε)
    (hk : (K:ℝ) < decline n + slope rule (n+1)) (hd : (required m:ℝ) < decline n) :
    ∃ c : ℕ, RateHit rule m K 0 ε n c := by
  have hpos := (Nat.cast_nonneg _).trans hd.le
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hpos)
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  rw [hde] at hd
  obtain ⟨c,hc,hmc,hs,hlog⟩ := unbounded_multiple hm (by exact_mod_cast hd : required m < d)
    ((decline n + slope rule n)/ε)
  rw [div_lt_iff₀ he] at hlog
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  exact ⟨c,hit_zero hn hc hmc (hs.trans hde.symm) hk he
    (by linarith only [hlog,mul_nonneg he.le hl])⟩

end ArithmeticDerivative.Collision.Ordinary
