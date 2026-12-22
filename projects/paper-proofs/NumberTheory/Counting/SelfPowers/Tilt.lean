module

public import NumberTheory.Counting.SelfPowers.Scale
public import NumberTheory.Counting.RankinLimit
public import NumberTheory.Counting.Rarity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two shifted Rankin exponents and a count

Split the product at N^d and N. To either side of the central interval,
a small shift of the exponent pays for the entire tail. We only take a
limit of partial sums over a fixed finite set of primes.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Real Filter Topology Finset Rankin PrimePairs
open scoped Classical

variable {c h d : ℝ} {P : ℕ → Prop} {N : ℕ}

private theorem prime_set (N : ℕ) : PrimeSet (primes 1 1 N) :=
  fun _ h => ((mem_primes (Nat.cast_nonneg _)).mp h).1

theorem count_pos (h1 : P 1) (hn : 0 < N) : (0:ℝ) < Counting.count P N := by
  exact_mod_cast card_pos.mpr (show ((Ioc 0 N).filter P).Nonempty from
    ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨one_pos,hn⟩,h1⟩⟩)

theorem log_count_upper (hp : Removes P id) (h1 : P 1) (hc : 0 < c)
    (hn : 0 < N) (hw : 0 < weight N) (hl : 1 < log N) :
    log (Counting.count P N) ≤ c * volume N + logPartition c N := by
  have hsub : (Ioc 0 N).filter P ⊆ supported P (primes 1 1 N) N := by
    intro n h
    obtain ⟨hn,hP⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hn,hP,fun p h => ?_⟩
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    rw [mem_primes (by positivity)]
    exact ⟨Nat.prime_of_mem_primeFactors h,by simp [Nat.ModEq,Nat.mod_one],
      Nat.cast_le.mpr ((Nat.le_of_dvd lo (Nat.dvd_of_mem_primeFactors h)).trans hi)⟩
  have hu := card_bound hp (prime_set N) (div_pos hc hw) hn hsub
  rw [show log N * (c / weight N) = c * volume N by rw [← balance hl]; field_simp] at hu
  exact (log_le_iff_le_exp (count_pos h1 hn)).mpr hu

private theorem bound_term (hc : 0 < c) (hh : 0 < h) (d : ℝ) (hw : 0 < weight N)
    (hN : 0 < N) (hl : 1 < log N) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ^ (-(c / weight N)) ≤
      exp (d * h * volume N) * (n:ℝ)^(-((c+h) / weight N)) +
      (if n ≤ N then exp (-(d*c) * volume N) else 0) +
      exp (-h * volume N) * (n:ℝ)^(-((c-h) / weight N)) := by
  have hn' : (0:ℝ) < n := by positivity
  simp only [rpow_def_of_pos hn',← exp_add]
  rcases le_or_gt N n with hx|hx
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (by split <;> positivity))
    have hlog : log N ≤ log n := log_le_log (by positivity) (by exact_mod_cast hx)
    rw [← balance hl] at hlog
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hlog hh.le]
  rw [ite_eq_left hx.le]
  refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
  rcases le_total (log n) (d * log N) with hb|hb <;> rw [← balance hl] at hb
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hb hh.le]
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    field_simp
    linarith only [hb]

private theorem partition_bound (hp : Removes P id) (hi : Inserts P id) (h1 : P 1)
    (hc : 0 < c) (hh : 0 < h) (hu : h < c) (d : ℝ)
    (hN : 0 < N) (hw : 0 < weight N) (hl : 1 < log N) :
    exp (logPartition c N) ≤
      exp (d*h*volume N + logPartition (c+h) N) +
      (Counting.count P N:ℝ) * exp (-(d*c) * volume N) +
      exp (-h*volume N + logPartition (c-h) N) := by
  refine le_of_tendsto (series_limit hp hi h1 (prime_set N) (div_pos hc hw)) ?_
  refine Eventually.of_forall fun K => ?_
  let S := supported P (primes 1 1 N) K
  have hsub : S.filter (· ≤ N) ⊆ (Ioc 0 N).filter P := by
    intro n hn
    obtain ⟨hm,hN⟩ := mem_filter.mp hn
    obtain ⟨hn,hP,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,hN⟩,hP⟩
  refine le_trans (sum_le_sum (s := S) (fun n hn =>
    bound_term hc hh d hw hN hl (mem_Ioc.mp (mem_filter.mp hn).1).1)) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,exp_add,exp_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (series_bound hp (prime_set N) (div_pos (add_pos hc hh) hw) K) (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (exp_pos _).le
  · exact mul_le_mul_of_nonneg_left
      (series_bound hp (prime_set N) (div_pos (sub_pos.mpr hu) hw) K) (exp_pos _).le

private theorem log_sum_three {x a b c : ℝ} (hx : exp x ≤ exp a + exp b + exp c) :
    x - log 3 ≤ a ∨ x - log 3 ≤ b ∨ x - log 3 ≤ c := by
  rw [← le_max_iff,← le_max_iff,sub_le_iff_le_add,← exp_le_exp,exp_add,exp_log (by norm_num)]
  refine hx.trans ?_
  have ha := exp_le_exp.mpr (le_max_left a (max b c))
  have hb := exp_le_exp.mpr ((le_max_left b c).trans (le_max_right a _))
  have hc := exp_le_exp.mpr ((le_max_right b c).trans (le_max_right a _))
  linarith

theorem log_count_lower (hp : Removes P id) (hi : Inserts P id) (h1 : P 1)
    (hc : 0 < c) (hh : 0 < h) (hu : h < c) (d : ℝ) (hn : 0 < N)
    (hw : 0 < weight N) (hl : 1 < log N) :
    logPartition c N - log 3 ≤ d*h*volume N + logPartition (c+h) N ∨
    logPartition c N - log 3 ≤ -(d*c)*volume N + log (Counting.count P N) ∨
    logPartition c N - log 3 ≤ -h*volume N + logPartition (c-h) N := by
  apply log_sum_three
  rw [exp_add (-(d*c) * _),exp_log (count_pos h1 hn),mul_comm (exp (-(d*c) * _))]
  exact partition_bound hp hi h1 hc hh hu d hn hw hl

end NumberTheory.Counting.SelfPowers
