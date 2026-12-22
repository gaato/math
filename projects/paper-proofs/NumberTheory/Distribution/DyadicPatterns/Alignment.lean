module

public import NumberTheory.Distribution.DyadicPatterns.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading a prescribed pattern at fractional offsets
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


/-- Disjoint test intervals of length H grid steps, with offsets
prescribed in finer units. The left endpoint is not tested. -/
def Realizes (s : Finset ℕ) (X k b H : ℕ) (F U : Finset ℕ) : Prop :=
  (∀ z ∈ U, X < 2^k*z ∧ 2^k*(z+H) ≤ 2*X ∧
    ∀ v ∈ Ioc 0 (2^k*H), 2^k*z+v ∈ s ↔ ∃ i ∈ F, v = 2^(k-b)*i) ∧
  ∀ z ∈ U, ∀ z' ∈ U, z < z' → z+H < z'

def span (b H : ℕ) := (2^b-1) + 2^b*H

def shifted (b : ℕ) (F : Finset ℕ) (i : ℕ) := decide (i-(2^b-1) ∈ F)

private def anchor (b x : ℕ) := (x+(2^b-1))/2^b

private theorem align {x b H : ℕ} (h : x ≡ 1 [MOD 2^(span b H+2)]) :
    2^b * anchor b x = x+(2^b-1) := by
  have hb := Nat.lt_two_pow_self (n := b)
  have he : b ≤ span b H+2 := by unfold span; omega
  apply Nat.mul_div_cancel'
  apply Nat.modEq_zero_iff_dvd.mp
  have h' := (h.of_dvd (Nat.pow_dvd_pow 2 he)).add_right (2^b-1)
  rw [show 1+(2^b-1) = 2^b by omega] at h'
  exact h'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

private theorem shift_mark (b j : ℕ) (F : Finset ℕ) (v : ℕ) :
    mark (shifted b F) j (2^j*(2^b-1)+v) = true ↔ ∃ i ∈ F, v = 2^j*i := by
  have hp : 0 < 2^j := by positivity
  unfold mark
  simp only [Nat.dvd_add_right (dvd_mul_right (2^j) (2^b-1)),Nat.mul_add_div hp,
    shifted,Nat.add_sub_cancel_left]
  split
  · rename_i h
    rw [decide_eq_true_eq]
    refine ⟨fun h' => ⟨_,h',(Nat.mul_div_cancel' h).symm⟩,?_⟩
    rintro ⟨i,hi,rfl⟩
    rwa [Nat.mul_div_cancel_left _ hp]
  rename_i h
  simp only [Bool.false_eq_true,false_iff]
  rintro ⟨i,_,hi⟩
  exact h ⟨i,hi⟩


theorem aligned_family (s : Finset ℕ) (X k b H : ℕ) (hbk : b ≤ k) (F : Finset ℕ) :
    let j := k-b
    let l := span b H
    let V := samples s l j (X/2^j) (2*(X/2^j)-l) (shifted b F)
    ∃ U, U.card = V.card ∧ Realizes s X k b H F U := by
  intro j l V
  have hj : 2^k = 2^j*2^b := by rw [← pow_add,Nat.sub_add_cancel hbk]
  have hh (x) (hx : x ∈ V) := (mem_samples.mp hx).2.1
  refine ⟨V.image (anchor b),card_image_iff.mpr ?_,?_,?_⟩
  · intro x hx y hy he
    have h₁ := align (hh x hx)
    rw [he,align (hh y hy)] at h₁
    exact Nat.add_right_cancel h₁.symm
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hc,h⟩ := mem_samples.mp hx
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    have he := align hc
    have hv : 2^k * anchor b x = 2^j*x+2^j*(2^b-1) := by
      rw [hj,mul_assoc,he,mul_add]
    refine ⟨?_,?_,?_⟩
    · rw [hv]
      exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^j)).mp ha)
        ((mul_comm ..).le.trans (Nat.le_add_right ..))
    · have hy : x+span b H ≤ 2*(X/2^j) := by omega
      calc
        _ = 2^j*(x+span b H) := by rw [mul_add,hv,hj,span]; ring
        _ ≤ 2^j*(2*(X/2^j)) := Nat.mul_le_mul_left _ hy
        _ ≤ 2*X := by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 (Nat.mul_div_le ..)
    intro v hv'
    have hle := (mem_Ioc.mp hv').2
    have hi : 2^j*(2^b-1)+v ∈ grid (span b H) j := by
      apply mem_grid.mpr
      rw [mul_comm _ (2^j),span,mul_add,← mul_assoc,← hj]
      exact Nat.add_le_add_left hle _
    rw [hv,add_assoc,h _ hi,shift_mark]
  intro z hz z' hz' hlt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
  have hp : 0 < 2^b := by positivity
  have ht := Nat.mul_lt_mul_of_pos_left hlt hp
  rw [align (hh x hx),align (hh y hy)] at ht
  have hs := separated (hh x hx) (hh y hy) (Nat.lt_of_add_lt_add_right ht)
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_add,align (hh x hx),align (hh y hy)]
  change x+((2^b-1) + 2^b*H) < y at hs
  omega

end NumberTheory.Distribution.DyadicPatterns
