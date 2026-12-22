module

public import ArithmeticDerivative.RationalFibers.Counting
public import NumberTheory.PrimePairs.Counts

/-!
# Counting all rational fibers in a height ball

A main term appears exactly at nonzero constants of the derivative.
Its size depends on the absolute numerator of the reduced target.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory.RationalHeight
open NumberTheory

noncomputable section
open Finset Real Filter Topology Rankin

variable {t x : ℚ} {N a p : ℕ} {B : ℝ}

def primes (a N : ℕ) := NumberTheory.PrimePairs.primes 1 1 (1 / (a:ℝ) * N)

theorem mem_primes (ha : 0 < a) : p ∈ primes a N ↔ p.Prime ∧ a*p ≤ N := by
  rw [primes,NumberTheory.PrimePairs.mem_primes (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),
    mul_comm (p:ℝ)]
  simp only [Nat.ModEq,Nat.mod_one,true_and,← Nat.cast_mul,Nat.cast_le]

theorem primes_limit (a : ℕ) : Tendsto (fun N : ℕ => (primes a N).card * (log N / (N:ℝ)))
    atTop (𝓝 (1/(a:ℝ))) := by
  have h := (NumberTheory.PrimePairs.primeCount_limit (m := 1) (a := 1) (by decide) (by decide)
    (show 0 ≤ 1 / (a:ℝ) by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Nat.totient_one,Nat.cast_one,div_one,NumberTheory.PrimePairs.primeCount,
    NumberTheory.PrimePairs.scale,primes] using h

def Active (t : ℚ) := t ≠ 0 ∧ Dq t = 0

open scoped Classical

/-- These prime multiples fit even before reducing the fraction. -/
def main (t : ℚ) (N : ℕ) :=
  if Active t ∧ t.den ≤ N then (primes t.num.natAbs N).image (fun p : ℕ => t * (p:ℚ)) else ∅

theorem main_card (t : ℚ) (N : ℕ) :
    (main t N).card = if Active t ∧ t.den ≤ N then (primes t.num.natAbs N).card else 0 := by
  unfold main
  split
  · rename_i h
    exact card_image_of_injective _ ((mul_right_injective₀ h.1.1).comp Rat.natCast_injective)
  exact card_empty

theorem main_subset (t : ℚ) (N : ℕ) : main t N ⊆ fiber t N := by
  unfold main
  split
  · rename_i h
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hl⟩ := (mem_primes (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr h.1.1))).mp hp
    exact mem_fiber.mpr ⟨(height_mul ..).trans (max_le hl h.2),(mul_prime_iff _ hp).mpr h.1.2⟩
  exact empty_subset _

theorem outside (h : x ∈ fiber t N \ main t N) : height x ≤ N ∧ Extra t x := by
  obtain ⟨hh,he⟩ := mem_sdiff.mp h
  obtain ⟨hh,hv⟩ := mem_fiber.mp hh
  refine ⟨hh,hv,fun ⟨hr,hd⟩ => he ?_⟩
  have ha : Active t := ⟨hr.1,hr.value.mp hv⟩
  obtain ⟨hl,hu⟩ := height_iff.mp hh
  rw [hd] at hu
  rw [main,ite_eq_left ⟨ha,hu⟩]
  obtain ⟨ht,p,hp,hx⟩ := hr
  rw [same_den hx hd] at hl
  exact mem_image.mpr ⟨p,(mem_primes (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht))).mpr ⟨hp,hl⟩,hx.symm⟩

def remainder (t : ℚ) (N : ℕ) := (fiber t N \ main t N).card

theorem split_count (t : ℚ) (N : ℕ) :
    (fiber t N).card = remainder t N +
      if Active t ∧ t.den ≤ N then (primes t.num.natAbs N).card else 0 := by
  rw [← main_card,remainder,card_sdiff_add_card_eq_card (main_subset ..)]

theorem remainder_bound (t : ℚ) (N : ℕ) :
    remainder t N ≤ 2 * Counting.count (fun n => n ∣ D n) N * ((repeated N).card + 2) + 1 :=
  signed_card_finite (t := t) fun _ => outside

/-- The second term is retained with an absolute error in the exponent. -/
theorem uniform_remainder_refined :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, (remainder t N:ℝ) ≤ N * exp (-saving N + 229*lossScale N) :=
  signed_card_refined.mono fun _ h t => h t _ (fun _ => outside)

/-- The endpoint √2 works uniformly, even for moving targets. -/
theorem uniform_remainder_strong :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, (remainder t N:ℝ) ≤ N * exp (-(√2 * √(log N * log (log N)))) :=
  signed_card_strong.mono fun _ h t => h t _ (fun _ => outside)

/-- The cutoff is independent of the rational target, its sign and its denominator. -/
theorem uniform_remainder (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, (remainder t N:ℝ) ≤ N * exp (-(B*rootLog N)) :=
  (signed_card hb).mono fun _ h t => h t _ (fun _ => outside)

theorem remainder_limit (T : ℕ → ℚ) (k : ℕ) :
    Tendsto (fun N : ℕ => (remainder (T N) N:ℝ) * (log N ^ k / (N:ℝ))) atTop (𝓝 0) := by
  have hlim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*k)).comp rootLog_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (pow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _))) ?_
  filter_upwards [eventually_gt_atTop 0,uniform_remainder (by norm_num : (0:ℝ) < 1)] with N hn h
  rw [Function.comp_apply,pow_mul,rootLog_sq]
  refine (mul_le_mul_of_nonneg_right (h (T N))
    (div_nonneg (pow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _))).trans ?_
  rw [one_mul]
  exact le_of_eq (by field_simp)

def coefficient (t : ℚ) : ℝ := if Active t then 1/(t.num.natAbs:ℝ) else 0

theorem fiber_limit (t : ℚ) :
    Tendsto (fun N : ℕ => (fiber t N).card * (log N / (N:ℝ))) atTop (𝓝 (coefficient t)) := by
  have hlim := remainder_limit (fun _ => t) 1
  by_cases h : Active t
  · have ht := hlim.add (primes_limit t.num.natAbs)
    rw [zero_add,← show coefficient t = 1 / (t.num.natAbs:ℝ) by simp [coefficient,h]] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop t.den] with N hn
    simp [split_count,h,hn,add_mul]
  simpa [split_count,h,coefficient] using hlim

theorem inactive (h : ¬Active t) (k : ℕ) :
    Tendsto (fun N : ℕ => (fiber t N).card * (log N ^ k / (N:ℝ))) atTop (𝓝 0) := by
  simp only [split_count,h,false_and,ite_false,add_zero]
  exact remainder_limit (fun _ => t) k

theorem active_iff :
    Active t ↔ ¬Tendsto (fun N : ℕ => (fiber t N).card * (log N / (N:ℝ))) atTop (𝓝 0) := by
  constructor
  · intro h hv
    have hh := tendsto_nhds_unique (fiber_limit t) hv
    rw [coefficient,ite_eq_left h] at hh
    exact one_div_ne_zero (by exact_mod_cast Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h.1)) hh
  contrapose
  exact fun h => by simpa using inactive h 1

end

end ArithmeticDerivative.RationalFibers
