module

public import ArithmeticDerivative.Summatory.Estimate
import Mathlib.Tactic.LinearCombination

/-!
# Optimality of the logarithmic factor

The size of a jump at a prime power detects the corresponding prime
value even for a signed derivative.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Distribution
open Finset Filter Topology Real Generalized

open Asymptotics

variable {d : ℕ → ℝ} {q : ℕ} {c : ℝ}

theorem power_value (hd : Generalized.Leibniz d) (q k : ℕ) :
    d (q^k) * q = (q:ℝ)^k * k * d q := by
  induction k with
  | zero => simp [at_one hd]
  | succ k ih =>
    rw [pow_succ,hd,nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    linear_combination (q:ℝ) * ih

theorem difference (d : ℕ → ℝ) {N : ℕ} (hn : 0 < N) :
    d N = error d N - error d (N-1) + K d * (N-1/2:ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [error,error,Nat.succ_sub_one,total_succ]
  push_cast
  ring

theorem jump_bound {N : ℕ} (hn : 0 < N) (hc : 0 ≤ c)
    (h₁ : |error d (N-1)| ≤ c * scale (N-1)) (h₂ : |error d N| ≤ c * scale N) :
    |d N| ≤ N * (2*c*log N + |K d|) := by
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (scale_mono (Nat.sub_le N 1)) hc)
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hb : |K d * (N-1/2:ℝ)| ≤ |K d| * N := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (N-1/2:ℝ))]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [difference d hn]
  apply (abs_add_le _ _).trans
  have ht := (abs_sub _ _).trans (add_le_add h₂ h₁')
  unfold scale at ht
  linarith

/-- A nonzero prime value forces a large error on one side of every
sufficiently large power of that prime. -/
theorem jumps (hd : Generalized.Leibniz d) (hq : q.Prime) (hc : 0 ≤ c)
    (h : 2*c*q*log q < |d q|) :
    ∀ᶠ k : ℕ in atTop,
      c * scale (q^k-1) < |error d (q^k-1)| ∨ c * scale (q^k) < |error d (q^k)| := by
  have hpos := sub_pos.mpr h
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
  filter_upwards [ht.eventually (eventually_gt_atTop ((q:ℝ) * |K d|))] with k hk
  by_contra! he
  have hb := mul_le_mul_of_nonneg_right (jump_bound (pow_pos hq.pos k) hc he.1 he.2)
    (Nat.cast_nonneg (α := ℝ) q)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← abs_mul, power_value hd, abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) k),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q),Nat.cast_pow,log_pow] at hb
  have hp : 0 < (q:ℝ)^k := pow_pos (by exact_mod_cast hq.pos) _
  rw [mul_assoc,mul_assoc] at hb
  have hh := le_of_mul_le_mul_left hb hp
  linarith

theorem large_errors (hd : Generalized.Leibniz d) (hq : q.Prime) (hc : 0 ≤ c)
    (h : 2*c*q*log q < |d q|) :
    ∃ᶠ N : ℕ in atTop, c * scale N < |error d N| := by
  rw [frequently_atTop]
  intro a
  obtain ⟨k,hk,ha⟩ := ((jumps hd hq hc h).and
    ((tendsto_pow_atTop_atTop_of_one_lt hq.one_lt).eventually (eventually_gt_atTop a))).exists
  rcases hk with he | he
  · exact ⟨q^k-1,by omega,he⟩
  exact ⟨q^k,ha.le,he⟩

theorem error_not_littleO (hd : Generalized.Leibniz d) (hq : q.Prime) (h : d q ≠ 0) :
    ¬error d =o[atTop] scale := by
  have hl := log_pos (by exact_mod_cast hq.one_lt : 1 < (q:ℝ))
  have hp := hq.pos
  have hab := abs_pos.mpr h
  let c := |d q| / (4*q*log q)
  have hc : 0 < c := by unfold c; positivity
  have hs : 2*c*q*log q < |d q| := by
    unfold c
    field_simp
    linarith
  intro he
  obtain ⟨N,hgt,hle⟩ := ((large_errors hd hq hc.le hs).and_eventually (he.bound hc)).exists
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg N)] at hle
  exact hgt.not_ge hle

theorem error_littleO_iff (hd : Generalized.Leibniz d) :
    error d =o[atTop] scale ↔ d = 0 := by
  constructor
  · intro h
    apply Generalized.unique hd (by intro a b; simp)
    intro q
    exact not_not.mp fun he => error_not_littleO hd q.property he h
  rintro rfl
  have hz : error 0 = fun _ => 0 := by
    funext n
    simp [error,total,K,coeff]
  rw [hz]
  exact isLittleO_zero _ _

end ArithmeticDerivative.Summatory
