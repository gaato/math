module

public import ArithmeticDerivative.Summatory.Correlation
public import ArithmeticDerivative.Summatory.Ordinary
import NumberTheory.Distribution.Units

/-!
# A bounded discrepancy identity linking the two main terms
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Correlations
open NumberTheory NumberTheory.Distribution NumberTheory.PrimeSeries
open Finset Filter Topology Real Generalized

/-- Density-weighted mass of a single positive prime power. -/
def marginal (z : Index) := if 0 < z.2 then mass z / modulus z else 0

theorem marginal_nonneg : 0 ≤ marginal := by
  intro z
  change 0 ≤ marginal z
  unfold marginal
  split
  · exact div_nonneg (mass_pos _).le (by positivity)
  exact le_rfl

theorem marginal_prime (i : ℕ) :
    HasSum (fun n => marginal (i,n)) (1/((p i:ℝ)*(p i-1:ℝ))) := by
  have hp : (1:ℝ) < p i := by exact_mod_cast (PrimeSeries.prime i).one_lt
  have ht := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(p i:ℝ))
    (by rw [div_lt_one (by positivity)]; exact hp)).mul_left (1/(p i:ℝ)^2)
  have he : 1/(p i:ℝ)^2 * (1-1/(p i:ℝ))⁻¹ = 1/((p i:ℝ)*(p i-1:ℝ)) := by
    rw [show 1-1/(p i:ℝ) = ((p i:ℝ)-1)/p i by field_simp]
    have := sub_pos.mpr hp
    field_simp
  rw [he] at ht
  have hh : HasSum (fun n => marginal (i,n+1)) (1/((p i:ℝ)*(p i-1:ℝ))) := by
    refine ht.congr_fun fun n => ?_
    simp only [marginal,Nat.succ_pos,↓reduceIte,modulus,mass,Nat.cast_pow,div_pow,one_pow]
    rw [pow_succ]
    field_simp
  simpa [marginal] using (hasSum_nat_add_iff (f := fun n => marginal (i,n)) 1).mp hh

theorem marginal_series : HasSum marginal ordinaryK := by
  have he : (fun i => ∑' n, marginal (i,n)) = fun i => 1/((p i:ℝ)*(p i-1:ℝ)) :=
    funext fun i => (marginal_prime i).tsum_eq
  have ht := (summable_prod_of_nonneg marginal_nonneg).mpr
    ⟨fun i => (marginal_prime i).summable,by rw [he]; exact ordinary_series.summable⟩
  rw [ht.hasSum_iff,ht.tsum_prod,he]
  exact ordinary_series.tsum_eq

theorem floor_count {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, bit (m ∣ n) = (⌊(N:ℝ)/m⌋₊:ℝ) := by
  have he (n : ℕ) : bit (m ∣ n) = if m ∣ n then 1 else 0 := by by_cases hd : m ∣ n <;> simp [hd]
  simp_rw [he]
  rw [← sum_filter,sum_multiples hm]
  simp

private theorem entry_gap (N : ℕ) (z : Index × Index) :
    N * (marginal z.1 * marginal z.2) - ∑ h ∈ Ioc 0 N, entry h z =
      (N / ((modulus z.1).gcd (modulus z.2):ℝ) -
        (⌊(N:ℝ) / (modulus z.1).gcd (modulus z.2)⌋₊:ℝ)) * entry 0 z := by
  let r := modulus z.1
  let s := modulus z.2
  have hr : 0 < r := modulus_pos _
  have hs : 0 < s := modulus_pos _
  have hg := Nat.gcd_pos_of_pos_left s hr
  by_cases hz : 0 < z.1.2 ∧ 0 < z.2.2
  case neg =>
    rcases not_and_or.mp hz with h|h <;> simp [marginal,entry,h]
  simp only [entry,hz,and_self,↓reduceIte,marginal,pairMass,chance,overlap,dvd_zero,
    bit_yes,← mul_sum,← sum_div]
  have he : (↑(r.gcd s):ℝ) * ↑(r.lcm s) = (r:ℝ) * s := by exact_mod_cast Nat.gcd_mul_lcm r s
  have ht := Nat.lcm_pos hr hs
  rw [sub_mul,floor_count hg]
  congr 1
  · simp only [← mul_div_assoc,← div_mul_eq_mul_div]
    field_simp
    rw [he]
  ring

theorem coefficient_gap (N : ℕ) :
    0 ≤ N * ordinaryK^2 - total coefficient N ∧
      N * ordinaryK^2 - total coefficient N ≤ coefficient 0 := by
  have hm := marginal_series.mul marginal_series
    (marginal_series.summable.mul_of_nonneg marginal_series.summable marginal_nonneg marginal_nonneg)
  rw [← sq] at hm
  have ht := (hm.mul_left (N:ℝ)).sub
    (hasSum_sum (s := Ioc 0 N) (f := entry) (fun i _ => pair_series i))
  constructor
  · refine hasSum_le (fun z => ?_) hasSum_zero ht
    rw [entry_gap]
    exact mul_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity))) (entry_nonneg _ _)
  refine hasSum_le (fun z => ?_) ht (pair_series 0)
  rw [entry_gap]
  exact mul_le_of_le_one_left (entry_nonneg _ _)
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)

theorem coefficient_mean : Tendsto (mean coefficient) atTop (𝓝 (ordinaryK^2)) := by
  have hl : Tendsto (fun N : ℕ => ordinaryK^2 - coefficient 0 / N)
      atTop (𝓝 (ordinaryK^2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := ordinaryK^2)).sub
      ((tendsto_const_nhds (x := coefficient 0)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    rw [mean,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
    linarith [(coefficient_gap N).2]
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [mean,div_le_iff₀ (by positivity)]
  linarith [(coefficient_gap N).1]

end ArithmeticDerivative.Summatory
