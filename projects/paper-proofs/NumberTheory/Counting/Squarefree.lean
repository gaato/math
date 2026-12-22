module

public import NumberTheory.Reciprocals.PrimeBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import NumberTheory.Distribution.Density
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic weights on squarefree products

For any subset of the primes below Y, the reciprocal sum over all
squarefree products is at most 2 + 8 log Y. A first moment of log d
shows that at least half the weight lies on products d ≤ Y⁴.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting

open Real Finset Distribution

variable {s : Finset ℕ} {Y : ℕ}

private theorem log_factors {n : ℕ} (hn : n ∈ Ioc 0 Y) (hs : s ⊆ primesBelow Y) :
    (∑ p ∈ s with p ∣ n, log p) ≤ log Y := by
  let t := s.filter fun p => p ∣ n
  obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
  have ht : t ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hs',hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesBelow.mp (hs hs')).2,hd,hn.ne'⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht (f := fun p : ℕ => log p)
    (fun p _ _ => log_natCast_nonneg p))
  have hp : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod (f := fun p : ℕ => (p:ℝ)) (fun p h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero),← Nat.cast_prod]
  exact log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hn n.prod_primeFactors_dvd).trans hu)

private theorem log_mean (hs : s ⊆ primesBelow Y) (hy : 0 < Y) :
    (∑ p ∈ s, log p / ((p:ℝ)+1)) ≤ 2 * log Y := by
  have h := sum_le_sum (s := Ioc 0 Y) fun _ hn => log_factors hn hs
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,sum_filter] at h
  rw [sum_comm] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Y:ℝ))).mp
  rw [mul_sum,mul_left_comm (Y:ℝ) 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hp'⟩ := mem_primesBelow.mp (hs hp)
  have hn := hp'.pos
  have h₁ : (1:ℝ) ≤ (Y:ℝ)/p := (one_le_div (by positivity)).mpr (by exact_mod_cast hl.le)
  have h₂ : (1:ℝ) ≤ ⌊(Y:ℝ)/p⌋₊ := by exact_mod_cast Nat.floor_pos.mpr h₁
  have h₃ : (Y:ℝ)/p ≤ 2 * ⌊(Y:ℝ)/p⌋₊ := by
    linarith only [h₂,Nat.lt_floor_add_one ((Y:ℝ)/p)]
  rw [← sum_filter,sum_multiples hn,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← mul_assoc]
  rw [mul_div_left_comm,mul_comm (log _)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right zero_le_one)).trans h₃)
    (log_natCast_nonneg p)

private def weight (t : Finset ℕ) := (↑(∏ p ∈ t, p) : ℝ)⁻¹

private theorem total (s : Finset ℕ) :
    (∑ t ∈ s.powerset, weight t) = ∏ p ∈ s, ((p:ℝ)⁻¹+1) := by
  rw [prod_add_one]
  simp only [weight,Nat.cast_prod,prod_inv_distrib]

private theorem moment (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ t ∈ s.powerset, weight t * log ↑(∏ p ∈ t, p)) =
      (∑ t ∈ s.powerset, weight t) * ∑ p ∈ s, log p / ((p:ℝ)+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    have hn := (hs p (mem_insert_self ..)).pos
    have hw (t : Finset ℕ) (ht : t ∈ s.powerset) :
        weight (insert p t) * log ↑(∏ q ∈ insert p t, q) =
          (p:ℝ)⁻¹ * (weight t * log p + weight t * log ↑(∏ q ∈ t, q)) := by
      have hpt : p ∉ t := fun h => hp (mem_powerset.mp ht h)
      have ht' : 0 < ∏ q ∈ t, q :=
        prod_pos fun q h => (hs' q (mem_powerset.mp ht h)).pos
      rw [weight,prod_insert hpt,Nat.cast_mul,log_mul (by positivity) (by positivity),weight]
      ring
    rw [sum_powerset_insert hp,sum_congr rfl hw,← mul_sum,sum_add_distrib,← sum_mul,
      ih hs',total,total,prod_insert hp,sum_insert hp]
    field_simp
    ring

private theorem small_weight (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    (∑ t ∈ s.powerset with (∏ p ∈ t, p) ≤ N, weight t) ≤ 1 + log N := by
  apply le_trans _ (harmonic_le_one_add_log N)
  rw [harmonic_eq_sum_Icc]
  push_cast
  have h (t : Finset ℕ) (ht : t ∈ s.powerset) : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => hs p (mem_powerset.mp ht hp)
  refine sum_le_sum_of_injOn (fun t : Finset ℕ => ∏ p ∈ t, p) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => by positivity)
  · intro t ht u hu he
    have hh := congrArg Nat.primeFactors he
    simpa only [Nat.primeFactors_prod (h t (mem_filter.mp ht).1),
      Nat.primeFactors_prod (h u (mem_filter.mp hu).1)] using hh
  intro d hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
  obtain ⟨ht,hu⟩ := mem_filter.mp ht
  exact mem_Icc.mpr ⟨prod_pos fun p hp => (h t ht p hp).pos,hu⟩

/-- The reciprocal sum over squarefree products of primes below Y. -/
theorem squarefree_product_le (hs : s ⊆ primesBelow Y) (hy : 1 < Y) :
    (∏ p ∈ s, ((p:ℝ)⁻¹+1)) ≤ 2 + 8*log Y := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (mem_primesBelow.mp (hs h)).2
  have hl := log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
  have hm := mul_le_mul_of_nonneg_left (log_mean hs (by omega))
    (sum_nonneg (s := s.powerset) (f := weight) (fun t _ => by unfold weight; positivity))
  rw [← moment hp] at hm
  have hu := small_weight hp (Y^4)
  have h₁ (t : Finset ℕ) (ht : ¬(∏ p ∈ t, p) ≤ Y^4) :
      weight t * (4*log Y) ≤ weight t * log ↑(∏ p ∈ t, p) := by
    apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
    have h₂ := log_le_log (by positivity : (0:ℝ) < ↑(Y^4 : ℕ))
      (by exact_mod_cast (le_of_not_ge ht) : (↑(Y^4 : ℕ):ℝ) ≤ ↑(∏ p ∈ t, p))
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using h₂
  have h₂ := sum_le_sum (s := s.powerset.filter fun t => ¬(∏ p ∈ t, p) ≤ Y^4)
    fun t ht => h₁ t (mem_filter.mp ht).2
  rw [← sum_mul] at h₂
  have h₃ := h₂.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t _ _ => mul_nonneg (by unfold weight; positivity) (log_natCast_nonneg _))).trans hm)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hu
  rw [← total]
  apply (mul_le_mul_iff_left₀ hl).mp
  have h₄ := sum_filter_add_sum_filter_not s.powerset (fun t => (∏ p ∈ t, p) ≤ Y^4) weight
  linarith only [h₃,mul_le_mul_of_nonneg_right hu hl.le,congrArg (· * log Y) h₄]

end NumberTheory.Counting
