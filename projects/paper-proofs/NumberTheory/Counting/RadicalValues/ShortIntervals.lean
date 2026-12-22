module

public import NumberTheory.Counting.RadicalValues.PolynomialRoots
public import NumberTheory.DivisorBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short intervals with a polynomial congruence and a radical cutoff -/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Finset Polynomial Real UniqueFactorizationMonoid
open scoped Classical

variable {F : ℤ[X]} {σ : ℝ}

private theorem divisor_lower {m : ℕ} (hm : 0 < m) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors hm.ne']
  apply pow_card_le_prod
  intro p hp
  have he := Finsupp.mem_support_iff.mp (show p ∈ m.factorization.support from hp)
  omega

theorem omega_subpower (d : ℕ) (hd : 0 < d) (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 0 < m → (d : ℝ)^m.primeFactors.card ≤ B*(m:ℝ)^σ := by
  obtain ⟨C,hC,h⟩ := NumberTheory.divisor_bound (show 0 < σ/d by positivity)
  refine ⟨C^d,by positivity,fun m hm => ?_⟩
  have h₁ : d^m.primeFactors.card ≤ m.divisors.card ^ d := calc
    _ ≤ (2^d)^m.primeFactors.card := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = (2^m.primeFactors.card)^d := by rw [← pow_mul,mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (divisor_lower hm) _
  have h₂ := pow_le_pow_left₀ (by positivity) (h m hm) d
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity)] at h₂
  exact le_trans (by exact_mod_cast h₁) h₂

theorem PolynomialRoots.subpower (hd : 0 < F.natDegree)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 0 < m →
      ((classes (values F) m).card : ℝ) ≤ B*(m:ℝ)^σ := by
  obtain ⟨C,hC,h⟩ := omega_subpower F.natDegree hd hσ
  let D := F.resultant F.derivative
  have hc : Certificate F D := certificate hd hs
  have hp := Int.natAbs_pos.mpr hc.1
  refine ⟨C * (D.natAbs:ℝ)^3,by positivity,fun m hm => ?_⟩
  have he := (count hc hd m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.gcd_le_right m hp) 3))
  rw [mul_right_comm]
  exact le_trans (by exact_mod_cast he) (mul_le_mul_of_nonneg_right (h m hm) (by positivity))

/-- A whole range of residue bounds, with one common integer majorant. -/
theorem PolynomialRoots.uniform (hd : 0 < F.natDegree)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 0 < T → ∃ D : ℕ, (D : ℝ) ≤ B*(T:ℝ)^σ ∧
      ∀ m ∈ Icc 1 T, (classes (values F) m).card ≤ D := by
  obtain ⟨B,hB,h⟩ := PolynomialRoots.subpower hd hs hσ
  refine ⟨B,hB,fun T _ => ⟨⌊B*(T:ℝ)^σ⌋₊,Nat.floor_le (by positivity),fun m hm => ?_⟩⟩
  obtain ⟨hp,hl⟩ := mem_Icc.mp hm
  exact Nat.le_floor ((h m hp).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by exact_mod_cast hl) hσ.le) hB.le))

/-- The reciprocal-radical sum and the corresponding counting estimate,
with one loss exponent and independent real cutoffs. -/
theorem radical_sum (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∑ m ∈ Icc 1 ⌊T⌋₊, (↑(radical m : ℕ):ℝ)⁻¹) ≤ C*T^σ ∧
      ∀ K : ℝ, 0 ≤ K →
        (((Icc 1 ⌊T⌋₊).filter fun m => (↑(radical m : ℕ):ℝ) ≤ K).card:ℝ) ≤
          C*K*T^σ := by
  obtain ⟨A,hA,ha⟩ := PowerNeighbours.mass_bound (show 0 < σ/(4:ℕ) by positivity)
  obtain ⟨B,hB,hb⟩ := Radicals.count hσ
  refine ⟨max A B,by positivity,fun T hT => ⟨?_,fun K hK => ?_⟩⟩
  · have h := ha ⌊T⌋₊
    rw [scaled_power (by decide : 0 < 4)] at h
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_pow
      (by decide : 0 < 4))) (fun _ _ _ => by positivity)).trans (h.trans ?_)
    exact mul_le_mul (le_max_left ..) (rpow_le_rpow (by positivity)
      (Nat.floor_le (by positivity)) hσ.le) (by positivity) (by positivity)
  · refine (hb ⌊T⌋₊ K hK).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) hK)
      (rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hσ.le)
      (by positivity) (by positivity)

/-- The index of the congruence also determines the length of its interval. -/
def short (F : ℤ[X]) (A T K : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ T ∧ (m : ℤ) ∣ F.eval (n : ℤ) ∧
    (radical m : ℕ) ≤ K ∧ (n : ℝ) ≤ A*K*m / (radical m : ℕ)}

private theorem short_nat (hd : 0 < F.natDegree)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T K : ℕ, 0 < T →
      (((((Icc 1 T).filter fun m => radical m ≤ K).biUnion
        (congruences (values F) K)).card) : ℝ) ≤ C*K*(T : ℝ)^σ := by
  obtain ⟨B,hB,hb⟩ := PolynomialRoots.uniform hd hs (show 0 < σ/2 by positivity)
  obtain ⟨A,hA,ha⟩ := PowerNeighbours.mass_bound (show 0 < σ/2/(4:ℕ) by positivity)
  refine ⟨2*B*A,by positivity,fun T K hT => ?_⟩
  obtain ⟨D,hD,he⟩ := hb T hT
  have hm := ha T
  rw [scaled_power (by decide : 0 < 4)] at hm
  have sub : ((Icc 1 T).filter fun m => radical m ≤ K) ⊆ Icc 1 (T^4) :=
    (filter_subset ..).trans (Icc_subset_Icc_right (Nat.le_pow (by decide)))
  have hu := union_cost (K := K) (D := 2*D) (s := congruences (values F) K) sub
    (fun m h => by
      obtain ⟨hi,hr⟩ := mem_filter.mp h
      exact (congruence_bound (mem_Icc.mp hi).1 hr).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (he m hi))))
  refine hu.trans ?_
  push_cast
  calc
    _ ≤ (K : ℝ)*(2*(B*(T : ℝ)^(σ/2))) * (A*(T : ℝ)^(σ/2)) :=
      mul_le_mul (by gcongr) hm (PowerNeighbours.mass_nonneg _) (by positivity)
    _ = 2*B*A*K*((T : ℝ)^(σ/2)*(T : ℝ)^(σ/2)) := by ring
    _ = _ := by rw [← rpow_add (by positivity : 0 < (T:ℝ)),add_halves]

/-- The short-congruence estimate with arbitrary real cutoffs. -/
theorem short_bound (hd : 0 < F.natDegree)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) {A : ℝ} (hA : 1 ≤ A) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T K : ℝ, 1 ≤ T → 1 ≤ K →
      (short F A T K).Finite ∧ ((short F A T K).ncard : ℝ) ≤ C*K*T^σ := by
  obtain ⟨B,hB,h⟩ := short_nat hd hs hσ
  refine ⟨B*(A+1),by positivity,fun T K hT hK => ?_⟩
  let k := ⌈A*K⌉₊
  have hk : A*K ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : K ≤ (k : ℝ) := (le_mul_of_one_le_left (by positivity) hA).trans hk
  let U := ((Icc 1 ⌊T⌋₊).filter fun m => radical m ≤ k).biUnion (congruences (values F) k)
  have hu : short F A T K ⊆ ↑U := by
    rintro n ⟨hn,m,hm,hmt,hdv,hr,hl⟩
    refine mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor hmt⟩,?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,?_⟩, Int.natCast_dvd.mp hdv⟩⟩
    · exact_mod_cast hr.trans hk'
    · have hp := Nat.radical_pos m
      apply (Nat.le_div_iff_mul_le hp).mpr
      exact_mod_cast ((le_div_iff₀ (by positivity : (0:ℝ) < (radical m : ℕ))).mp hl).trans
        (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg m))
  refine ⟨U.finite_toSet.subset hu,?_⟩
  have hv : (short F A T K).ncard ≤ U.card :=
    (Set.ncard_le_ncard hu U.finite_toSet).trans_eq (Set.ncard_coe_finset _)
  have he : (k : ℝ) ≤ (A+1)*K := by
    have hx : (k : ℝ) < A*K+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hpos : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hT
  refine (Nat.cast_le.mpr hv).trans ((h _ k hpos).trans ?_)
  rw [mul_assoc B (A+1) K]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he hB.le)
    (rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hσ.le)
    (by positivity) (by positivity)

end NumberTheory.Counting.RadicalValues
