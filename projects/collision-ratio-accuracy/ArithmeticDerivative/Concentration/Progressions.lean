module

public import ArithmeticDerivative.Concentration.Law
public import NumberTheory.Correlations.Congruences

/-!
# Small mean logarithmic derivative on selected progressions
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.Correlations
open NumberTheory
open Finset Filter Distribution Summatory
open scoped Topology

variable {d b q K N : ℕ} {ε : ℝ}

theorem linear_hits (hq : 0 < q) (hb : d.Coprime b) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, bit (q ∣ d*n+b) ≤ (N:ℝ)/q + 1 := by
  by_cases hc : q.Coprime d
  · obtain ⟨r,hr,he⟩ := NumberTheory.linear_residue hq hc b
    have h (n : ℕ) : q ∣ d*n+b ↔ n ≡ r [MOD q] := by
      rw [add_comm,he,Nat.ModEq,Nat.mod_eq_of_lt hr]
    simp_rw [h]
    have hb := (le_abs_self _).trans (residue_count hq r N)
    unfold total at hb
    linarith only [hb]
  have h (n : ℕ) : ¬ q ∣ d*n+b := by
    intro hh
    have ht := dvd_trans (Nat.gcd_dvd_left q d) hh
    have hu : q.gcd d ∣ b := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right q d) n)).mpr ht
    exact hc (Nat.dvd_one.mp (by
      rw [← show d.gcd b = 1 from hb]
      exact Nat.dvd_gcd (Nat.gcd_dvd_right q d) hu))
  simp only [bit_no (h _),sum_const_zero]
  positivity

private theorem progression_trunc {R K : ℕ} (hk : K ≤ R) (hb : d.Coprime b) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (trunc R (d*n+b)-trunc K (d*n+b)) ≤
      N * (∑ z ∈ powers R \ powers K, marginal z) + ∑ z ∈ powers R \ powers K, mass z := by
  simp only [trunc,← sum_sdiff_eq_sub (powers_mono hk)]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum,marginal,ite_eq_left (mem_powers.mp (mem_sdiff.mp hz).1).1]
  exact (mul_le_mul_of_nonneg_left (linear_hits (modulus_pos z) hb N)
    (mass_pos z).le).trans_eq (by ring)

/-- The coefficient of N is independent of the progression, even
when its step varies. R bounds its largest value. -/
theorem progression_tail {R : ℕ} (hR : 0 < R) (hk : K ≤ R)
    (hb : d.Coprime b) (hb' : 0 < b) (hr : d*N+b ≤ R) :
    (∑ n ∈ Ioc 0 N, ((L (d*n+b):ℝ)-trunc K (d*n+b))) ≤
      N * (∑ z ∈ powers R \ powers K, marginal z) + Real.log R * logCost := by
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) : (L (d*n+b):ℝ) = trunc R (d*n+b) :=
    expansion (by omega) ((Nat.add_le_add_right (Nat.mul_le_mul_left d (mem_Ioc.mp hn).2) b).trans hr)
  rw [sum_congr rfl fun n hn => congrArg (fun y => y - trunc K (d*n+b)) (he n hn)]
  exact (progression_trunc hk hb N).trans (add_le_add (le_refl _)
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun z _ _ => (mass_pos z).le)).trans
      (mass_bound hR)))

theorem progression_total {R : ℕ} (hR : 0 < R)
    (hb : d.Coprime b) (hb' : 0 < b) (hr : d*N+b ≤ R) :
    (∑ n ∈ Ioc 0 N, (L (d*n+b):ℝ)) ≤ N * ordinaryK + Real.log R * logCost := by
  have h := (progression_tail hR (Nat.zero_le R) hb hb' hr).trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (marginal_series.summable.sum_le_tsum _ (fun z _ => marginal_nonneg z))
      (Nat.cast_nonneg N)) (le_refl _))
  have h₀ : powers 0 = ∅ := by simp [powers]
  simpa only [trunc,h₀,sum_empty,sub_zero,marginal_series.tsum_eq] using h

theorem trunc_unit (hd : outside ∅ K ∣ d) (hb : d.Coprime b) (n : ℕ) : trunc K (d*n+b) = 0 := by
  have hm : d*n+b ≡ b [MOD outside ∅ K] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd n)).add_right b
  rw [sub_eq_zero.mp (by simpa using marked_difference hm : trunc K (d*n+b) - trunc K b = 0)]
  apply sum_eq_zero
  intro z hz
  have hpos : 1 < modulus z :=
    one_lt_pow₀ (PrimeSeries.prime _).one_lt (mem_powers.mp hz).1.ne'
  have hzd : modulus z ∣ d := dvd_trans
    (show modulus z ∣ outside ∅ K from dvd_prod_of_mem modulus (mem_filter.mpr ⟨hz,by simp⟩)) hd
  have hzb : ¬modulus z ∣ b := fun h => hpos.ne' (Nat.dvd_one.mp (by
    rw [← show d.gcd b = 1 from hb]
    exact Nat.dvd_gcd hzd h))
  rw [bit_no hzb,mul_zero]

/-- Choose a fixed modulus so every positive multiple gives the
desired bound on every reduced residue class for that multiple. -/
theorem small_progressions (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ d : ℕ, 0 < d → B ∣ d → ∀ b : ℕ, d.Coprime b →
      ∀ᶠ N : ℕ in atTop, ∑ n ∈ Ioc 0 N, (L (d*n+b):ℝ) < N * ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := (marginal_tail ht).exists
  refine ⟨outside ∅ K,outside_pos ..,fun d hd h b hb => ?_⟩
  obtain ⟨R,hR,hL⟩ := ((eventually_ge_atTop K).and (tail_linear hd b ht)).exists
  have hu : Tendsto (fun n : ℕ => (∑ z ∈ powers R \ powers K, mass z)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually (gt_mem_nhds ht),eventually_gt_atTop 0] with N hh hn
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < N)] at hh
  have h₁ := progression_trunc hR hb N
  simp only [trunc_unit h hb,sub_zero] at h₁
  have h₂ := (sum_le_sum (s := Ioc 0 N) (fun n _ =>
    le_abs_self ((L (d*n+b):ℝ) - trunc R (d*n+b)))).trans (hL N)
  rw [sum_sub_distrib] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hK R hR).le (Nat.cast_nonneg N)
  linarith only [h₁,h₂,h₃,hh]

end ArithmeticDerivative.Concentration
