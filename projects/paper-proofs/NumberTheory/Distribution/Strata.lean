module

public import NumberTheory.Distribution.Units

/-!
# Counting on multiples and on valuation strata

Partition by the exact number of copies of a factor below a threshold,
leaving one last class of multiples above the threshold. These lemmas
work for arbitrary predicates.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Filter Topology

theorem Density.on_multiples {P Q : ℕ → Prop} {a : ℝ} {c : ℕ}
    (h : Density P a) (hc : 0 < c) (hd : ∀ n, Q n → c ∣ n)
    (he : ∀ u, Q (c*u) ↔ P u) : Density Q (a/c) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)/c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hp := (density_iff_mean.mp h).comp (tendsto_nat_floor_atTop.comp ht)
  have hs := hp.mul ((tendsto_nat_floor_div_atTop.comp ht).div_const (c:ℝ))
  rw [← mul_div_assoc,mul_one] at hs
  apply density_of_mean
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_atTop.comp ht).eventually
    (eventually_gt_atTop 0)] with N hn hm
  have eq : total (fun n => bit (Q n)) N = total (fun i => bit (P i)) ⌊(N:ℝ)/c⌋₊ := by
    rw [total,← sum_subset (filter_subset (fun n => c ∣ n) (Ioc 0 N)),sum_multiples hc]
    · exact sum_congr rfl fun i _ => by rw [mul_comm i c, he]
    intro n hn hn'
    exact bit_no (fun hQ => hn' (mem_filter.mpr ⟨hn,hd n hQ⟩))
  simp only [mean,Function.comp_apply,eq] at hm ⊢
  field_simp

theorem density_by_power {P : ℕ → Prop} {p K : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (s : ∀ j < K, Density (fun n => P n ∧ p^j ∣ n ∧ ¬p^(j+1) ∣ n) (f j))
    (top : Density (fun n => P n ∧ p^K ∣ n) a) :
    Density P (a + ∑ j ∈ range K, f j) := by
  induction K generalizing a with
  | zero => simpa using top
  | succ K ih =>
    have hh : Density (fun n => P n ∧ p^K ∣ n) (a+f K) := by
      refine density_sum top (s K (Nat.lt_succ_self _)) fun n => ?_
      by_cases hd : p^(K+1) ∣ n
      · have hd' := dvd_trans (pow_dvd_pow p (Nat.le_succ K)) hd
        simp [hd,hd']
      simp [hd]
    rw [sum_range_succ,add_comm _ (f K),← add_assoc]
    exact ih (fun j hj => s j (Nat.lt_succ_of_lt hj)) hh

end NumberTheory.Distribution
