module

public import NumberTheory.Counting.RadicalValues.GeometricFactors
public import NumberTheory.Counting.RadicalValues.Neighbours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The factorable neighbours have a square-root cutoff
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid PowerNeighbours
variable {X Y J K : ℕ}

/-- Only a square plus one escapes the two-factor argument. -/
def factored (X Y : ℕ) := neighbours X Y \ (inputs squarePlusOne X Y).image squarePlusOne

private theorem encode (hJ : Nat.log 2 X < J) (hK : Y ≤ K^2)
    (c : ℕ) (hc : c ∈ factored X Y) :
    ∃ (s : Bool) (j q a t x : ℕ), 2 ≤ j ∧ j < J ∧ 1 < q ∧ Orientation s j q a x ∧
      a*t = x ∧ max x (q^j) = c ∧ (a ∈ smallThrough X (J*K) ∨ t ∈ smallThrough X (J*K)) := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hc
  obtain ⟨hm,q,j,x,hq,hj,hx,hr,he,hc⟩ := mem_filter.mp hc
  obtain ⟨hu,hv⟩ := max_le_iff.mp (hc.le.trans (mem_Icc.mp hm).2)
  have hj' := (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hq j).trans hv)).trans_lt hJ
  have hd : ∃ (s : Bool) (a t : ℕ), Orientation s j q a x ∧ a*t = x ∧ a.gcd t ≤ j := by
    rcases he with h|h
    · rcases Nat.even_or_odd j with ⟨i,hi⟩|ho
      · exfalso
        have hv' : (q^i)^2 = q^j := by rw [← pow_mul,mul_two,hi]
        have ha : squarePlusOne (q^i) = x := by rw [squarePlusOne,hv',h]
        have hp : 0 < q := by omega
        have hn : q^i ≤ X :=
          (Nat.le_pow (by decide : 0 < 2)).trans (hv'.le.trans hv)
        apply hs
        refine mem_image.mpr ⟨q^i,mem_filter.mpr ⟨mem_Icc.mpr
          ⟨show 0 < q^i by positivity,hn⟩,by rwa [ha]⟩,?_⟩
        rw [ha]; omega
      exact ⟨true,positive_factor hj ho h⟩
    exact ⟨false,negative_factor hj hq h⟩
  obtain ⟨s,a,t,h,hp,hg⟩ := hd
  refine ⟨s,j,q,a,t,x,hj,hj',hq,h,hp,hc,
    small_factor hx (hu.trans (Nat.le_pow (by decide))) hp ?_⟩
  rw [← mul_assoc,mul_pow]
  have h₁ : a.gcd t ≤ (2*J)^2 :=
    (hg.trans hj'.le).trans ((show J ≤ 2*J by omega).trans (Nat.le_pow (by decide)))
  exact Nat.mul_le_mul h₁ (hr.trans hK)

theorem factored_bound (hJ : Nat.log 2 X < J) (hK : Y ≤ K^2) :
    (factored X Y).card ≤ 4*J*(smallThrough X (J*K)).card := by
  let S := factored X Y
  let R := smallThrough X (J*K)
  choose! s j q a t x hj hj' hq ho hp hc hm using encode hJ hK
  let key (c : ℕ) := (s c,j c,if a c ∈ R then (true,a c) else (false,t c))
  have hu : S.card ≤ ((univ : Finset Bool) ×ˢ range J ×ˢ (univ : Finset Bool) ×ˢ R).card := by
    apply card_le_card_of_injOn key
    · intro c h
      refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (hj' c h),?_⟩⟩
      dsimp only [key]
      split
      · exact mem_product.mpr ⟨mem_univ _,by assumption⟩
      next hh => exact mem_product.mpr ⟨mem_univ _,(hm c h).resolve_left hh⟩
    intro c h d g he
    simp only [key,Prod.mk.injEq] at he
    obtain ⟨hs,hj₁,hk⟩ := he
    have ho' := ho d g
    rw [← hs,← hj₁] at ho'
    have eq : q c = q d := by
      split at hk <;> split at hk <;> simp at hk
      · exact (ho c h).first (hk.symm ▸ ho')
      have hh := hp d g
      rw [← hk] at hh
      exact Orientation.second (hj c h) (hq c h) (hq d g) (ho c h) ho' (hp c h) hh
    rw [← eq] at ho'
    rw [← hc c h,← hc d g,(ho c h).value ho',eq,hj₁]
  apply hu.trans_eq
  simp [R]
  ring

open Real

/-- All exponents and both signs are allowed. After removing squares
plus one, the loss beyond √Y is smaller than every power of X. -/
theorem factored_count {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < X → 0 < Y →
      ((factored X Y).card:ℝ) ≤ C*(X:ℝ)^σ*√Y := by
  let δ := σ/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,ha⟩ := NumberTheory.divisor_bound hδ
  obtain ⟨B,hB,hb⟩ := mass_bound (show 0 < δ/4 by positivity)
  refine ⟨16*A^2*B,by positivity,fun X Y hx hy => ?_⟩
  let J := Nat.log 2 X+1
  let K := ⌈√(Y:ℝ)⌉₊
  have hY : 1 ≤ √(Y:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hy)
  have hK : Y ≤ K^2 := by
    have h : √(Y:ℝ) ≤ K := Nat.le_ceil _
    exact_mod_cast (sqrt_le_iff.mp h).2
  have hk : (K:ℝ) ≤ 2*√(Y:ℝ) :=
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ √(Y:ℝ))).le.trans (by linarith)
  have hj : (J:ℝ) ≤ A*(X:ℝ)^δ := by
    have ht := ha (2^Nat.log 2 X) (by positivity)
    rw [Nat.divisors_prime_pow Nat.prime_two,card_map,card_range] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hx.ne')) hδ.le) hA.le)
  have hm : mass X ≤ B*(X:ℝ)^δ := by
    have he := scaled_power (K := X) (n := 4) (by decide) δ
    rw [Nat.cast_ofNat] at he
    simpa only [he] using hb X
  apply (Nat.cast_le.mpr (factored_bound (Nat.lt_succ_self _) hK)).trans
  change (↑(4*J*(smallThrough X (J*K)).card:ℕ):ℝ) ≤ _
  have hl := smallThrough_bound X (J*K)
  push_cast at hl ⊢
  apply (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 4*J)).trans
  have he : (X:ℝ)^σ = (X:ℝ)^δ*(X:ℝ)^δ*(X:ℝ)^δ := by
    rw [← rpow_add (by positivity),← rpow_add (by positivity)]
    rw [show δ+δ+δ = σ by unfold δ; ring]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hj hk (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)) hm (mass_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (mass_nonneg _)) (by positivity)).trans
  rw [he]
  exact le_of_eq (by ring)

end NumberTheory.Counting.RadicalValues
