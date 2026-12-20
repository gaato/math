module

public import NumberTheory.ResiduePatterns.Approximation
public import ArithmeticDerivative.Concentration.Truncation
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Isolating finitely many marked primes
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns
open NumberTheory.Correlations
open NumberTheory NumberTheory.PrimeSeries
open Finset Summatory Distribution Filter

variable {q n m K a b : ℕ} {S : Finset ℕ}

noncomputable def outside (S : Finset ℕ) (K : ℕ) :=
  ∏ z ∈ powers K with p z.1 ∉ S, modulus z

theorem outside_pos (S : Finset ℕ) (K : ℕ) : 0 < outside S K :=
  prod_pos fun z _ => modulus_pos z

theorem outside_coprime (hq : q.Prime) (h : q ∈ S) (K : ℕ) : (outside S K).Coprime q := by
  rw [Nat.coprime_comm,outside,Nat.coprime_prod_right_iff]
  intro z hz
  have he : q ≠ p z.1 := by rintro rfl; exact (mem_filter.mp hz).2 h
  exact ((Nat.coprime_primes hq (PrimeSeries.prime _)).mpr he).pow_right _

/-- Truncated prime exponent, counting positive powers up to K. -/
noncomputable def digits (K q n : ℕ) : ℤ :=
  ∑ z ∈ powers K, if p z.1 = q ∧ modulus z ∣ n then 1 else 0

theorem digits_zero (K : ℕ) (h : ¬ q ∣ n) : digits K q n = 0 := by
  apply sum_eq_zero
  intro z hz
  rw [ite_eq_right_iff]
  rintro ⟨rfl,hd⟩
  exact (h ((dvd_pow_self _ (mem_powers.mp hz).1.ne').trans hd)).elim

theorem digits_one (hq : q.Prime) (hK : q ≤ K) (hn : q ∣ n) (hs : ¬q^2 ∣ n) :
    digits K q n = 1 := by
  let i := Nat.count Nat.Prime q
  have h : p i = q := Nat.nth_count hq
  have hm : modulus (i,1) = q := by simp [modulus,h]
  have he : (i,1) ∈ powers K := mem_powers.mpr ⟨Nat.one_pos,hm.trans_le hK⟩
  rw [digits,sum_eq_single_of_mem (i,1) he,ite_eq_left (show p i = q ∧ modulus (i,1) ∣ n by
    rw [hm]; exact ⟨h,hn⟩)]
  intro z hz hne
  apply ite_eq_right
  rintro ⟨hp,hd⟩
  have hi := p_strict.injective (hp.trans h.symm)
  have hv := (mem_powers.mp hz).1
  have hl : 2 ≤ z.2 := by
    by_contra! he
    exact hne (Prod.ext hi (show z.2 = 1 by omega))
  rw [modulus,hp] at hd
  exact hs ((pow_dvd_pow q hl).trans hd)

theorem digits_weight (K q n : ℕ) :
    ((digits K q n:ℝ)/q) = ∑ z ∈ powers K,
      if p z.1 = q then mass z * bit (modulus z ∣ n) else 0 := by
  rw [digits,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro z _
  by_cases h : p z.1 = q <;> by_cases h' : modulus z ∣ n <;> simp [h,h',mass]

theorem marked_difference (h : n ≡ m [MOD outside S K]) :
    trunc K n - trunc K m =
      ∑ q ∈ S, (((digits K q n - digits K q m:ℤ):ℝ) / q) := by
  simp only [Int.cast_sub,sub_div,digits_weight]
  rw [sum_sub_distrib,sum_comm,sum_comm (s := S),trunc,trunc,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  by_cases hp : p z.1 ∈ S
  · simp [hp]
  have hd : modulus z ∣ outside S K := dvd_prod_of_mem modulus (mem_filter.mpr ⟨hz,hp⟩)
  simp only [← h.dvd_iff hd,sub_self]

theorem approx_slope : Approx (fun n => (L n:ℝ)) 1 := by
  refine ⟨0,fun S hs _ ε hε => ?_⟩
  obtain ⟨K,hk,h⟩ := ((eventually_ge_atTop (S.sup id)).and (tail_total hε)).exists
  refine ⟨outside S K,outside_pos _ _,fun q hq => outside_coprime (hs q hq) hq K,
    trunc K,?_,?_⟩
  · intro n m hn
    refine ⟨_,marked_difference hn,?_⟩
    intro q hq hd hd' hm
    have hu : ¬q ∣ m := fun he => (hs q hq).not_dvd_one ((hm.dvd_iff (dvd_refl _)).mp he)
    rw [digits_one (hs q hq) ((le_sup hq).trans hk) hd hd',digits_zero _ hu,sub_zero]
  simpa using h

/-- Both residues give units at a large marked prime, since the
constant term and the value at one are strictly positive. -/
theorem approx_shift (ha : 0 < a) (hb : 0 < b) :
    Approx (fun n => (L (a*n+b):ℝ)) 0 := by
  refine ⟨a+b,fun S hs hl ε hε => ?_⟩
  obtain ⟨K,h⟩ := (tail_linear ha b hε).exists
  refine ⟨outside S K,outside_pos _ _,fun q hq => outside_coprime (hs q hq) hq K,
    fun n => trunc K (a*n+b),?_,h⟩
  intro n m hn
  refine ⟨_,marked_difference ((hn.mul_left a).add_right b),?_⟩
  intro q hq hd _ hm
  have ht := hl q hq
  have hz : n ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hd
  have hr : ¬q ∣ a*n+b := by
    rw [((hz.mul_left a).add_right b).dvd_iff (dvd_refl _),mul_zero,zero_add]
    exact Nat.not_dvd_of_pos_of_lt hb (by omega)
  have hw : ¬q ∣ a*m+b := by
    rw [((hm.mul_left a).add_right b).dvd_iff (dvd_refl _),mul_one]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ht
  rw [digits_zero _ hr,digits_zero _ hw,sub_zero]

end ArithmeticDerivative.Concentration
