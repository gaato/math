module

public import ArithmeticDerivative.Concentration.Phase.Avoidance
import NumberTheory.ResiduePatterns.RealWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No point masses in the limiting odd-prime score

At an odd period b, the numbers 2u with u odd up to 2b run through
every residue. This lets us use the real-coefficient concentration
bound on L(u) and L(2u+1), with fixed affine forms.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter NumberTheory.Distribution Concentration

variable {a ε : ℝ}

theorem period_top : Tendsto period atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (N+3)
  filter_upwards [eventually_ge_atTop p] with R hR
  exact le_trans (by omega : N ≤ p)
    (Nat.le_of_dvd (period_pos R) (odd_prime_period h (by omega) hR))

/-- Odd inputs give a full period of the odd-prime pair, with half the weight. -/
theorem residue_mean (R : ℕ) (g : ℝ → ℝ → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    average (period R) (fun r => g (oddPart R r) (oddPart R (r+1))) ≤
      mean (fun u => g (trunc R u) (trunc R (2^1*u+1))) (2*period R) := by
  let b := period R
  have hb := period_pos R
  have ho := period_odd R
  let f := fun i => 2*(2*i+1)%b
  have hi : Set.InjOn f ↑(range b) := by
    intro i him j hjm he
    have hh : 2*(2*i+1) ≡ 2*(2*j+1) [MOD b] := he
    have hh' := (hh.cancel_left_of_coprime ho).add_right_cancel' 1
    exact (hh'.cancel_left_of_coprime ho).eq_of_lt_of_lt (mem_range.mp him) (mem_range.mp hjm)
  have hs : (range b).image f = range b := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hi).ge
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hb)
  rw [average,mean,total,Nat.cast_mul,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ∑ r ∈ range b, _ ≤ _
  rw [← hs,sum_image hi]
  refine sum_le_sum_of_injOn (fun i => 2*i+1) ?_ ?_ ?_ (fun _ _ _ => hg _ _)
  · intro i _ j _ he
    dsimp at he
    omega
  · intro u hu
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    have := mem_range.mp hi'
    change 2*i+1 ∈ Ioc 0 (2*b)
    rw [mem_Ioc]
    omega
  intro i _
  have he : f i ≡ 2^1*(2*i+1) [MOD period R] := Nat.mod_modEq _ _
  rw [oddPart_periodic he,oddPart_periodic (he.add_right 1),oddPart_mul,
    oddPart_odd R (by omega : ¬2 ∣ 2*i+1),oddPart_odd R (by omega : ¬2 ∣ 2^1*(2*i+1)+1)]

private def fullScore (a : ℝ) (u : ℕ) := score a (L u) (L (2*u+1))

private theorem full_diffuse (ha : topRate < a) :
    NumberTheory.ResiduePatterns.Diffuse (fullScore a) := by
  let c := log 4 * gamma a
  have hd := zero_lt_one.trans (gamma_gt ha)
  have hc : 0 < c := mul_pos log_four_pos hd
  let v := -(gamma a-1)/gamma a
  have hf := approx_slope.add_real (approx_shift (by decide : 0 < 2) one_pos) v
  intro ε he
  obtain ⟨η,hη,h⟩ := hf.diffuse ε he
  refine ⟨c*η,mul_pos hc hη,?_⟩
  filter_upwards [h] with N hn x
  apply lt_of_le_of_lt _ (hn (x/c))
  unfold mean total
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  have hx : fullScore a u - x =
      c * ((L u:ℝ) + v*L (2*u+1) - x/c) := by
    rw [mul_sub,mul_div_cancel₀ _ hc.ne']
    unfold fullScore score c v
    field_simp
    ring
  rw [hx,abs_mul,abs_of_pos hc,mul_lt_mul_iff_right₀ hc]

private theorem score_tail (ha : topRate < a) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N : ℕ,
      ∑ u ∈ Ioc 0 N, |approx a R 1 u - fullScore a u| ≤ N*ε := by
  let c := log 4 * gamma a
  have hg := gamma_gt ha
  have hc : 0 < c := mul_pos log_four_pos (zero_lt_one.trans hg)
  let δ := ε / (2*c)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : 2*c*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [tail_total hd,tail_linear (by decide : 0 < 2) 1 hd] with R hl hr N
  have h (u : ℕ) (hu : u ∈ Ioc 0 N) :
      |approx a R 1 u - fullScore a u| ≤
        c * |(L u:ℝ)-trunc R u| + c * |(L (2*u+1):ℝ)-trunc R (2*u+1)| := by
    have h₁ := tail_nonneg R (mem_Ioc.mp hu).1
    have h₂ := tail_nonneg R (Nat.succ_pos (2*u))
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂,abs_le,approx,pow_one,fullScore]
    unfold score c
    constructor <;> linarith only [mul_nonneg hc.le h₁, mul_nonneg log_four_pos.le h₂,
      mul_nonneg (mul_pos log_four_pos (sub_pos.mpr hg)).le h₂]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hl N) hc.le,mul_le_mul_of_nonneg_left (hr N) hc.le,
    congrArg (fun z => (N:ℝ)*z) heq]

theorem residue_diffuse (ha : topRate < a) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R : ℕ in atTop, ∀ z : ℝ,
      average (period R) (fun r => bit (|residueScore a R r-z| < η)) ≤ ε := by
  obtain ⟨d,hd,hf⟩ := full_diffuse ha _ (half_pos he)
  let η := d/2
  have hη : 0 < η := half_pos hd
  have htop : Tendsto (fun R => 2*period R) atTop atTop :=
    tendsto_atTop_mono (fun R => by omega) period_top
  refine ⟨η,hη,?_⟩
  filter_upwards [htop.eventually hf,score_tail ha (mul_pos hη (half_pos he))] with R hR ht z
  apply (residue_mean R (fun x y => bit (|score a x y-z| < η)) (fun _ _ => bit_nonneg _)).trans
  change mean (fun u => bit (|approx a R 1 u-z| < η)) _ ≤ ε
  let N := 2*period R
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (period_pos R)
  have h (u : ℕ) (_ : u ∈ Ioc 0 N) :
      η * bit (|approx a R 1 u-z| < η) ≤
        η * bit (|fullScore a u-z| < d) + |approx a R 1 u-fullScore a u| := by
    by_cases hu : |approx a R 1 u-z| < η
    · rw [bit_yes hu]
      by_cases hi : |fullScore a u-z| < d
      · rw [bit_yes hi]
        exact le_add_of_nonneg_right (abs_nonneg _)
      rw [bit_no hi]
      unfold η at *
      linarith only [hi,hu,abs_sub_le (fullScore a u) (approx a R 1 u) z,
        abs_sub_comm (fullScore a u) (approx a R 1 u)]
    rw [bit_no hu,mul_zero]
    exact add_nonneg (mul_nonneg hη.le (bit_nonneg _)) (abs_nonneg _)
  have hi := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  have hu := (div_lt_iff₀ hN).mp (hR z)
  unfold mean total
  apply (div_le_iff₀ hN).mpr
  apply le_of_mul_le_mul_left _ hη
  unfold total at hu
  linarith only [hi,ht N,mul_lt_mul_of_pos_left hu hη]

end ArithmeticDerivative.Collision.Ordinary.Phase
