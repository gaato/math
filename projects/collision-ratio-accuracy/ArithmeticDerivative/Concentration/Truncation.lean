module

public import ArithmeticDerivative.Summatory.Mean

/-!
# Uniform approximation by finite prime-power sums
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.Correlations
open NumberTheory.Distribution
open Finset Filter Summatory
open scoped Topology

noncomputable def trunc (K n : ℕ) : ℝ := ∑ z ∈ powers K, mass z * bit (modulus z ∣ n)

theorem tail_eq {K n R : ℕ} (hn : 0 < n) (hr : n ≤ R) (hk : K ≤ R) :
    (L n:ℝ) - trunc K n =
      ∑ z ∈ powers R \ powers K, mass z * bit (modulus z ∣ n) := by
  rw [trunc,expansion hn hr,← sum_sdiff_eq_sub (powers_mono hk)]

theorem tail_nonneg (K : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ (L n:ℝ) - trunc K n := by
  rw [tail_eq hn (le_max_left n K) (le_max_right n K)]
  exact sum_nonneg fun z _ => mul_nonneg (mass_pos z).le (bit_nonneg _)

private theorem f_tail {f : Index → ℝ} {c : ℝ} (hf : HasSum f c)
    (hn : ∀ z, 0 ≤ f z) (hz : ∀ z : Index, ¬ 0 < z.2 → f z = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ R ≥ K, ∑ z ∈ powers R \ powers K, f z < ε := by
  have hlim : Tendsto (fun T : Finset Index => ∑ z ∈ T, f z) atTop (𝓝 c) := hf
  obtain ⟨T,hT⟩ := (show ∃ T : Finset Index, c - ε < ∑ z ∈ T, f z from
    (hlim.eventually (lt_mem_nhds (sub_lt_self _ he))).exists)
  filter_upwards [eventually_ge_atTop (T.sup modulus)] with K hK R hR
  have hsub : T.filter (fun z => 0 < z.2) ⊆ powers K := by
    intro z hz
    exact mem_powers.mpr ⟨(mem_filter.mp hz).2,(le_sup (mem_filter.mp hz).1).trans hK⟩
  have heq : ∑ z ∈ T.filter (fun z => 0 < z.2), f z = ∑ z ∈ T, f z := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases h : 0 < z.2
      · exact ite_eq_left h
      simp [hz z h]
  rw [← heq] at hT
  have hl := hT.trans_le (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hn _)
  have hr := hf.summable.sum_le_tsum (powers R) (fun _ _ => hn _)
  rw [hf.tsum_eq] at hr
  rw [sum_sdiff_eq_sub (powers_mono hR)]
  linarith only [hl,hr]

theorem marginal_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ R ≥ K, ∑ z ∈ powers R \ powers K, marginal z < ε :=
  f_tail marginal_series (fun z => marginal_nonneg z) (fun z h => by simp [marginal,h]) he

/-- Absolute mean error bounded uniformly in the length of the interval. -/
theorem tail_total {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
      ∑ n ∈ Ioc 0 N, |(L n:ℝ) - trunc K n| ≤ N * ε := by
  filter_upwards [marginal_tail he] with K hk N
  let R := max N K
  have ht (n) (hn : n ∈ Ioc 0 N) :
      |(L n:ℝ) - trunc K n| = ∑ z ∈ powers R \ powers K, mass z * bit (modulus z ∣ n) := by
    rw [abs_of_nonneg (tail_nonneg _ (mem_Ioc.mp hn).1)]
    exact tail_eq (mem_Ioc.mp hn).1 ((mem_Ioc.mp hn).2.trans (le_max_left ..)) (le_max_right ..)
  rw [sum_congr rfl ht,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk R (le_max_right ..)).le (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum,floor_count (modulus_pos z),marginal,ite_eq_left (mem_powers.mp (mem_sdiff.mp hz).1).1]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (mass_pos z).le).trans_eq ?_
  ring

/-- Reindexing by any fixed increasing affine form only changes
the cost of the cutoff by a constant factor. -/
theorem tail_linear {a : ℕ} (ha : 0 < a) (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ,
      ∑ n ∈ Ioc 0 N, |(L (a*n+b):ℝ) - trunc K (a*n+b)| ≤ N * ε := by
  have hd : (0:ℝ) < a+b := by positivity
  filter_upwards [tail_total (div_pos he hd)] with K hk N
  refine le_trans ?_ ((hk ((a+b)*N)).trans_eq ?_)
  · refine sum_le_sum_of_injOn (fun n => a*n+b) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
    · intro x _ y _ hh
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel hh)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,ht⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by positivity,by nlinarith⟩
  push_cast
  field_simp

end ArithmeticDerivative.Concentration
