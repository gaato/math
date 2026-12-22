module

public import ArithmeticDerivative.RationalFibers.Asymptotic
import ArithmeticDerivative.RationalFibers.FactorBlocks
import NumberTheory.Counting.BalancedDivisor
import NumberTheory.DivisorBound
import Mathlib.Analysis.PSeries

/-!
# A uniform power saving for the rational fibers

Sum the three-fifths bound over the square and cube parts of the
numerator. The two series converge. Only the divisor function and the
number of possible denominators cost arbitrarily small powers of N.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory NumberTheory.RationalHeight Finset Filter Real
open scoped Classical

variable {N a c b s d B : ℕ} {t : ℚ} {ε : ℝ}

namespace PowerBound

/-- Nonnegative summable weights for the square and cube parts. -/
private def weight (k : ℕ) (n : ℕ) := 1 / (n:ℝ)^((k:ℝ)*((3:ℝ)/5))

private theorem sum_weight {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, weight k n ≤ ∑' n, weight k n := by
  have hs : Summable (weight k) := Real.summable_one_div_nat_rpow.mpr
    (by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk])
  exact hs.sum_le_tsum _ (fun _ _ => by unfold weight; positivity)

private theorem cutoff (ha : 0 < a) (hc : 0 < c) (hn : a^2*c^3*s ≤ N) (hb : b^5 ≤ s^3) :
    b ≤ ⌊(N:ℝ)^(3/5:ℝ) * weight 2 a * weight 3 c⌋₊ := by
  have hr : (b:ℝ) ≤ (s:ℝ)^(3/5:ℝ) := calc
    _ = ((b:ℝ)^5)^((1:ℝ)/5) := by
      rw [← rpow_natCast_mul (by positivity)]
      norm_num
    _ ≤ ((s:ℝ)^3)^((1:ℝ)/5) := rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by norm_num)
    _ = _ := by rw [← rpow_natCast_mul (by positivity)]; norm_num
  rw [Nat.le_floor_iff (by unfold weight; positivity)]
  apply hr.trans
  have he := rpow_le_rpow (by positivity : 0 ≤ (a:ℝ)^2*c^3*s)
    (show (a:ℝ)^2*c^3*s ≤ N by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 3/5)
  simp only [mul_rpow (by positivity : (0:ℝ) ≤ (a:ℝ)^2*(c:ℝ)^3) (by positivity : (0:ℝ) ≤ s),
    mul_rpow (by positivity : (0:ℝ) ≤ (a:ℝ)^2) (by positivity : (0:ℝ) ≤ (c:ℝ)^3),
    ← rpow_natCast_mul (by positivity : (0:ℝ) ≤ a),
    ← rpow_natCast_mul (by positivity : (0:ℝ) ≤ c)] at he
  unfold weight
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans he

private def slices (S : Finset ℕ) (N a c : ℕ) :=
  let h := a^2*c^3
  (Ioc 0 N).filter fun s => Squarefree s ∧ s.Coprime h ∧ h*s ∈ S

variable {S : Finset ℕ} {T : ℤ}

private theorem sum_slices (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) :
    S.card ≤ ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, (slices S N a c).card := by
  let R := fun a c => (slices S N a c).image (fun s => a^2*c^3*s)
  have hsub : S ⊆ (Ioc 0 N).biUnion (fun a => (Ioc 0 N).biUnion (R a)) := by
    intro n hn
    obtain ⟨hn₀,hn'⟩ := hS n hn
    obtain ⟨a,c,s,ha,hc,hs,hf,hco,he⟩ := Counting.square_cube_split hn₀
    have ha' : a ≤ N := (Nat.le_of_dvd hn₀ (show a ∣ n from
      ⟨a*c^3*s,he.trans (by ring)⟩)).trans hn'
    have hc' : c ≤ N := (Nat.le_of_dvd hn₀ (show c ∣ n from
      ⟨a^2*c^2*s,he.trans (by ring)⟩)).trans hn'
    have hs' : s ≤ N := (Nat.le_of_dvd hn₀ (show s ∣ n from
      ⟨a^2*c^3,he.trans (mul_comm ..)⟩)).trans hn'
    exact mem_biUnion.mpr ⟨a,mem_Ioc.mpr ⟨ha,ha'⟩,mem_biUnion.mpr ⟨c,mem_Ioc.mpr ⟨hc,hc'⟩,
      mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs,hs'⟩,hf,hco,he ▸ hn⟩,he.symm⟩⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ =>
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))

private def weightSum : ℝ := (∑' a, weight 2 a) * (∑' c, weight 3 c)

private theorem weightSum_nonneg : 0 ≤ weightSum := by
  unfold weightSum weight
  positivity

/-- The convergent factors are independent of all height and target data. -/
private theorem numerator_bound (hd : d ≤ N)
    (htau : ∀ a : ℕ, 0 < a → a ≤ N^6 → a.divisors.card ≤ B)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ Good d T n) :
    (S.card:ℝ) ≤ (N:ℝ)^(3/5:ℝ) * weightSum * (2+2*B) := by
  apply (Nat.cast_le.mpr (sum_slices (N := N) (S := S)
    fun n hn => ⟨(hS n hn).1,(hS n hn).2.1⟩)).trans
  simp only [Nat.cast_sum]
  have hb (a) (ha : a ∈ Ioc 0 N) (c) (hc : c ∈ Ioc 0 N) :
      ((slices S N a c).card:ℝ) ≤ (N:ℝ)^(3/5:ℝ) * weight 2 a * weight 3 c * (2+2*B) := by
    have hm (s) (hs : s ∈ slices S N a c) := (mem_filter.mp hs).2
    have hl := block_card (S := slices S N a c) (h := a^2*c^3) (T := T) hd htau
      (fun s hs => ⟨(hm s hs).1,(hm s hs).2.1,(hS _ (hm s hs).2.2).2.2,
        (hS _ (hm s hs).2.2).2.1⟩)
      (fun s hs _ h => cutoff (mem_Ioc.mp ha).1 (mem_Ioc.mp hc).1 (hS _ (hm s hs).2.2).2.1 h)
    have hreal := (Nat.cast_le (α := ℝ)).mpr hl
    push_cast at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right
      (Nat.floor_le (by unfold weight; positivity)) (by positivity))
  refine (sum_le_sum fun a ha => sum_le_sum (hb a ha)).trans ?_
  simp_rw [← sum_mul,← mul_sum]
  rw [weightSum,← mul_assoc]
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (sum_weight (by decide : 2 ≤ 2) N) (by positivity))
      (sum_weight (by decide : 2 ≤ 3) N) (by unfold weight; positivity)
      (by unfold weight; positivity)) (by positivity)

private theorem power_numerators
    (htau : ∀ m : ℕ, 0 < m → m ≤ N^6 → m.divisors.card ≤ B) :
    NumeratorBound N ⌊(N:ℝ)^(3/5:ℝ)*weightSum*(2+2*B)⌋₊ := by
  intro t d hd hd' S hS
  refine Nat.le_floor ?_
  apply numerator_bound (T := (t*(d:ℚ)^2).num) hd' htau
  intro n hn
  obtain ⟨hn₀,hn',hc,he⟩ := hS _ hn
  exact ⟨hn₀,hn',good_of_extra hd hn₀ hc he⟩

private theorem short_divisors (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ m : ℕ, 0 < m → m ≤ N^6 →
      m.divisors.card ≤ ⌊C*(N:ℝ)^ε⌋₊ := by
  obtain ⟨C,hC,h⟩ := divisor_bound (show 0 < ε/6 by positivity)
  refine ⟨C,hC,fun N m hm hm' => Nat.le_floor ((h m hm).trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  have he : (m:ℝ) ≤ (N:ℝ)^6 := by exact_mod_cast hm'
  refine (rpow_le_rpow (by positivity) he (by positivity : 0 ≤ ε/6)).trans_eq ?_
  rw [← rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- A uniform bound on the full signed set, prior to extracting the remainder. -/
theorem signed_card_power (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ (t : ℚ) (U : Finset ℚ),
      (∀ x ∈ U, height x ≤ N ∧ Extra t x) → (U.card:ℝ) ≤ C*(N:ℝ)^(3/5+ε) := by
  obtain ⟨C,hC,hdiv⟩ := short_divisors (show 0 < ε/2 by positivity)
  obtain ⟨A,hden⟩ := Affine.homogeneous_bound (show 0 < ε/2 by positivity)
  have hw := weightSum_nonneg
  refine ⟨2*|A| * weightSum*(2+2*C)+1,by positivity,?_⟩
  intro N hN t U hU
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hd : (Counting.count (fun n => n ∣ D n) N:ℝ) ≤ |A| * (N:ℝ)^(ε/2) :=
    (div_le_iff₀ (by positivity)).mp ((hden N).trans (le_abs_self A))
  let B := ⌊C*(N:ℝ)^(ε/2)⌋₊
  have hb : 2+2*(B:ℝ) ≤ (2+2*C)*(N:ℝ)^(ε/2) := by
    have he : (B:ℝ) ≤ C*(N:ℝ)^(ε/2) := Nat.floor_le (by positivity)
    linarith [one_le_rpow hN' (by positivity : 0 ≤ ε/2)]
  have hm := (Nat.cast_le (α := ℝ)).mpr
    (signed_card_of_bound (power_numerators (hdiv N)) hU)
  push_cast at hm
  refine hm.trans ?_
  rw [add_mul _ 1,one_mul]
  apply add_le_add _ (one_le_rpow hN' (by positivity))
  calc
    _ ≤ 2*(|A| * (N:ℝ)^(ε/2)) * ((N:ℝ)^(3/5:ℝ)*weightSum*((2+2*C)*(N:ℝ)^(ε/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
        ((Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity) (by positivity)
    _ = _ := by
      rw [rpow_add (by positivity : (0:ℝ) < N) (3/5:ℝ),
        show (N:ℝ)^ε = (N:ℝ)^(ε/2) * (N:ℝ)^(ε/2) by
          rw [← rpow_add (by positivity),add_halves]]
      ring

end PowerBound
/-- The error after removing exactly the prime multiples counted by
`main` is O(N^(3/5+ε)) with one constant valid for all rational targets. -/
theorem uniform_remainder_power (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ t : ℚ,
      (remainder t N:ℝ) ≤ C*(N:ℝ)^(3/5+ε) := by
  obtain ⟨C,hC,h⟩ := PowerBound.signed_card_power hε
  exact ⟨C,hC,fun N hN t => h N hN t _ (fun _ => outside)⟩

end ArithmeticDerivative.RationalFibers
