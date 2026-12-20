module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Prime counts and pairs in arithmetic progressions

The normalized count is measured in units of x / log x even if the
cutoff is a fixed fraction of x.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.PrimePairs
open Finset Filter Topology Real

variable {m a b : ℕ} {x u v : ℝ}

def primes (m a : ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ p ≡ a [MOD m]

theorem primes_mono (m a : ℕ) : Monotone (primes m a) :=
  fun _ _ h => filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h))

theorem mem_primes {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primes m a x ↔ p.Prime ∧ p ≡ a [MOD m] ∧ (p:ℝ) ≤ x := by
  rw [primes,mem_filter,mem_Ioc,Nat.le_floor_iff hx]
  exact ⟨fun ⟨⟨_,h⟩,hp,he⟩ => ⟨hp,he,h⟩,fun ⟨hp,he,h⟩ => ⟨⟨hp.pos,h⟩,hp,he⟩⟩

def scale (x : ℝ) := log x / x

def primeCount (m a : ℕ) (u x : ℝ) : ℝ := (primes m a (u*x)).card * scale x

def triangle (m a b : ℕ) (u x : ℝ) : ℝ :=
  (∑ p ∈ primes m a (u*x), ((primes m b (x-p)).card:ℝ)) * scale x ^ 2

theorem primeCount_limit (hm : 0 < m) (ha : a.Coprime m) (hu : 0 ≤ u) :
    Tendsto (primeCount m a u) atTop (𝓝 (u / m.totient)) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    unfold primeCount primes; simp
  let : NeZero m := ⟨hm.ne'⟩
  have hp := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_id.const_mul_atTop h)
  have hr : Tendsto (fun x => 1 + log u / log x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := log u)).div_atTop tendsto_log_atTop |>.const_add 1
  have ht := (hp.const_mul u).div hr one_ne_zero
  rw [div_one,← div_eq_mul_inv] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    hr.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hh
  have hx' := log_pos hx
  have hux : 0 < x := by linarith
  have hv : 1 + log u / log x ≠ 0 := ne_of_gt hh
  simp only [Function.comp_apply,Pi.div_apply,id_eq,primeCount,primes,scale,
    log_mul h.ne' hux.ne']
  rw [div_eq_iff hv]
  field_simp
  ring

def strip (m a b : ℕ) (u v w x : ℝ) :=
  (primeCount m a v x - primeCount m a u x) * primeCount m b (1-w) x

theorem strip_bounds (m a b : ℕ) (hx : 0 ≤ x) (hu : 0 ≤ u) (huv : u ≤ v) :
    strip m a b u v v x ≤ triangle m a b v x - triangle m a b u x ∧
    triangle m a b v x - triangle m a b u x ≤ strip m a b u v u x := by
  let S := primes m a (v*x) \ primes m a (u*x)
  have hsub := primes_mono m a (mul_le_mul_of_nonneg_right huv hx)
  have he (w : ℝ) : strip m a b u v w x =
      (∑ _p ∈ S, ((primes m b ((1-w)*x)).card:ℝ)) * scale x ^2 := by
    rw [sum_const,nsmul_eq_mul,show S = _ from rfl,card_sdiff_of_subset hsub,
      Nat.cast_sub (card_le_card hsub)]
    unfold strip primeCount
    ring
  rw [he,he,triangle,triangle,← sub_mul,← sum_sdiff_eq_sub hsub]
  have hh (p : ℕ) (hp : p ∈ S) : (1-v)*x ≤ x-p ∧ x-p ≤ (1-u)*x := by
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp,ha,hle⟩ := (mem_primes (mul_nonneg (hu.trans huv) hx : 0 ≤ v*x)).mp hp₁
    have hlt : u*x < p := lt_of_not_ge (fun h => hp₂ ((mem_primes
      (by positivity : 0 ≤ u*x)).mpr ⟨hp,ha,h⟩))
    constructor <;> linarith
  exact ⟨mul_le_mul_of_nonneg_right (sum_le_sum fun p hp =>
    Nat.cast_le.mpr (card_le_card (primes_mono m b (hh p hp).1))) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (sum_le_sum fun p hp =>
      Nat.cast_le.mpr (card_le_card (primes_mono m b (hh p hp).2))) (sq_nonneg _)⟩

theorem strip_limit (hm : 0 < m) (ha : a.Coprime m) (hb : b.Coprime m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) {w : ℝ} (hw : w ≤ 1) :
    Tendsto (strip m a b u v w) atTop
      (𝓝 ((v-u)*(1-w) / (m.totient:ℝ)^2)) := by
  have ht := ((primeCount_limit hm ha hv).sub (primeCount_limit hm ha hu)).mul
    (primeCount_limit hm hb (sub_nonneg.mpr hw))
  rw [← sub_div,div_mul_div_comm,← sq] at ht
  exact ht

end NumberTheory.PrimePairs
