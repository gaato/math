module

public import ArithmeticDerivative.Concentration.Inverse.Lower
public import ArithmeticDerivative.Concentration.Inverse.Boundary
public import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Number of successful reduced indices at tolerance a/n

The power exponent is 1-H/a above H. At H, only powers of two
can occur on either side of the divisibility constraint.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Asymptotics NumberTheory.Distribution Finset Filter Real

variable {n X m K : ℕ} {a : ℝ}

theorem inverseCount_nonneg (m K : ℕ) (a : ℝ) (X : ℕ) : 0 ≤ inverseCount m K a X := by
  unfold inverseCount total
  exact sum_nonneg fun _ _ => bit_nonneg _

/-- Every exponent strictly between zero and one occurs, even with a
fixed divisibility requirement and a fixed lower bound on the output. -/
theorem inverse_power_law (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    inverseCount m K a =Θ[atTop] (fun X : ℕ => (X:ℝ)^(1-topRate/a)) := by
  obtain ⟨C,_,hC⟩ := inverse_upper m K ha
  obtain ⟨c,hc,hc'⟩ := inverse_lower hm K ha
  constructor
  · refine isBigO_iff.mpr ⟨C,.of_forall fun X => ?_⟩
    rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (inverseCount_nonneg ..),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg X) _)]
    exact hC X
  refine isBigO_iff.mpr ⟨c⁻¹,hc'.mono fun X hx => ?_⟩
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (inverseCount_nonneg ..),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg X) _),le_inv_mul_iff₀ hc]
  exact hx

theorem inverseCount_tendsto (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    Tendsto (inverseCount m K a) atTop atTop := by
  obtain ⟨c,hc,h⟩ := inverse_lower hm K ha
  have ht := sub_pos.mpr ((div_lt_one (topRate_pos.trans ha)).mpr ha)
  exact tendsto_atTop_mono' _ h
    (((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

theorem inverseCount_congr {P Q : ℕ → Prop} (h : ∀ᶠ n in atTop, P n ↔ Q n) :
    ∃ d : ℝ, ∀ᶠ X : ℕ in atTop, total (fun n => bit (P n)) X =
      total (fun n => bit (Q n)) X + d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨total (fun n => bit (P n)) N - total (fun n => bit (Q n)) N,?_⟩
  filter_upwards [eventually_ge_atTop N] with X hX
  have he : (∑ n ∈ Ioc N X, bit (P n)) = ∑ n ∈ Ioc N X, bit (Q n) :=
    sum_congr rfl fun n hn => by rw [hN n (mem_Ioc.mp hn).1.le]
  unfold total
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hX,← sum_Ioc_consecutive (fun n => bit (Q n))
    (Nat.zero_le _) hX,he]
  ring

private theorem finite_count (h : ∀ᶠ n : ℕ in atTop, ¬Covers m K (a/n) n) :
    ∃ d : ℝ, ∀ᶠ X in atTop, inverseCount m K a X = d := by
  obtain ⟨d,hd⟩ := inverseCount_congr (P := fun n : ℕ => Covers m K (a/n) n)
    (Q := fun _ => False) (h.mono fun n hn => iff_false_intro hn)
  refine ⟨d,hd.mono fun X hX => ?_⟩
  simpa [inverseCount,total] using hX

/-- Exact count at the critical coefficient. The two missing exponents
among 1 through floor(log₂ X) are 1 and 3. -/
theorem critical_count (hX : 8 ≤ X) :
    inverseCount 1 0 topRate X = (Nat.log 2 X:ℝ)-2 := by
  classical
  have h₃ : 3 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  let S := insert 2 (Ioc 3 (Nat.log 2 X))
  have hs : 2 ∉ Ioc 3 (Nat.log 2 X) := by simp
  have ht : S.card = Nat.log 2 X - 2 := by
    unfold S
    rw [card_insert_of_notMem hs,Nat.card_Ioc]
    omega
  have he : S.image (fun k => 2^k : ℕ → ℕ) =
      (Ioc 0 X).filter (fun n : ℕ => Covers 1 0 (topRate/n) n) := by
    ext n
    simp only [mem_image, S, mem_insert,mem_Ioc,mem_filter,inverse_iff]
    constructor
    · rintro ⟨k,hk,rfl⟩
      have h : k ≤ Nat.log 2 X := by omega
      have hk' : 1 < 2^k := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
      refine ⟨⟨by omega,Nat.pow_le_of_le_log (by omega) h⟩,hk',?_⟩
      rcases hk with rfl|h
      · exact Or.inl rfl
      exact Or.inr ⟨k,by omega,rfl⟩
    rintro ⟨⟨_,hx⟩,_,rfl|⟨k,hk,rfl⟩⟩
    · exact ⟨2,Or.inl rfl,rfl⟩
    exact ⟨k,Or.inr ⟨by omega,Nat.le_log_of_pow_le (by decide) hx⟩,rfl⟩
  have hi : Function.Injective (fun k : ℕ => (2:ℕ)^k) :=
    (show StrictMono (fun k : ℕ => (2:ℕ)^k) from
      fun _ _ h => Nat.pow_lt_pow_right (by decide) h).injective
  rw [inverseCount_card,← he,card_image_of_injective _ hi,ht,Nat.cast_sub (by omega),Nat.cast_ofNat]

/-- At the boundary every fixed power of two costs at most a constant
number of successful indices, independent of the cutoff X. -/
theorem critical_count_offset (r K : ℕ) :
    ∃ d : ℝ, ∀ᶠ X : ℕ in atTop, inverseCount (2^r) K topRate X = (Nat.log 2 X:ℝ)+d := by
  have he : ∀ᶠ n : ℕ in atTop, Covers (2^r) K (topRate/n) n ↔ Covers 1 0 (topRate/n) n := by
    filter_upwards [critical_eventually (2^r) K, critical_eventually 1 0] with n ha hb
    rw [ha,hb,and_iff_right (show ∃ j : ℕ, 2^r = 2^j from ⟨r,rfl⟩),
      and_iff_right (show ∃ j : ℕ, 1 = 2^j from ⟨0,rfl⟩)]
  obtain ⟨d,hd⟩ := inverseCount_congr he
  refine ⟨d-2,?_⟩
  filter_upwards [hd,eventually_ge_atTop 8] with X hX hx
  change inverseCount (2^r) K topRate X = inverseCount 1 0 topRate X + d at hX
  rw [hX,critical_count hx]
  ring

theorem inverse_frequently_iff (hm : 0 < m) (K : ℕ) (a : ℝ) :
    (∃ᶠ n : ℕ in atTop, Covers m K (a/n) n) ↔
      topRate < a ∨ (a = topRate ∧ ∃ r : ℕ, m = 2^r) := by
  constructor
  · intro h
    have hu : topRate ≤ a := (inverse_frequently K a).mp (h.mono fun n hn r hr => by
      obtain ⟨c,g⟩ := hn r hr
      exact ⟨c,{g with multiple := one_dvd _}⟩)
    rcases hu.eq_or_lt with rfl|ha
    · obtain ⟨n,hn⟩ := h.exists
      exact Or.inr ⟨rfl,hn.critical_modulus⟩
    exact Or.inl ha
  rintro (ha|⟨rfl,h⟩)
  · by_contra hf
    obtain ⟨d,hd⟩ := finite_count (not_frequently.mp hf)
    obtain ⟨_,hX,hX'⟩ := (hd.and ((inverseCount_tendsto hm K ha).eventually
      (eventually_gt_atTop d))).exists
    exact hX'.ne hX.symm
  rw [frequently_congr (critical_eventually _ _)]
  exact frequently_atTop.mpr fun N => ⟨2^N,Nat.lt_two_pow_self.le,h,N,rfl⟩

theorem subcritical_count (hm : 0 < m) (K : ℕ) (ha : a < topRate) :
    ∃ d : ℝ, ∀ᶠ X in atTop, inverseCount m K a X = d :=
  finite_count (not_frequently.mp fun h => by
    rcases (inverse_frequently_iff hm K a).mp h with hh|hh
    · exact ha.not_ge hh.le
    exact ha.ne hh.1)

end ArithmeticDerivative.Collision.Ordinary
