module

public import NumberTheory.Counting.RadicalValues.SectorPowers
public import NumberTheory.Counting.RadicalValues.Fibres
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform elementary bound on the power fibres of n²+1
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open PowerNeighbours Zsqrtd
variable {k K : ℕ}

def squarePlusOne (n : ℕ) := n^2+1

private theorem root {r : ℕ} (hr : r ∈ classes squarePlusOne k) :
    k ∣ r^2+1 := by
  obtain ⟨_,n,rfl,hd⟩ := mem_filter.mp hr
  exact (((Nat.mod_modEq n k).pow 2).add_right 1).dvd_iff (dvd_refl k) |>.mpr hd

theorem classes_bound (hk : 0 < k) :
    (classes squarePlusOne k).card ≤ k.divisors.card * 2 := by
  by_cases he : k = 1
  · subst k
    exact (card_filter_le ..).trans (by simp)
  apply roots_bound hk
  · intro r hr
    have hd := root hr
    have hp : 0 < r := by
      by_contra! h
      rw [show r = 0 by omega] at hd
      simp at hd
      contradiction
    exact ⟨hp,(mem_range.mp (mem_filter.mp hr).1).le,
      Nat.Coprime.of_dvd hd (dvd_pow_self r (by decide : 2 ≠ 0))
        (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm⟩
  intro a ha b hb
  simpa only [show b^2+1-(a^2+1) = b^2-a^2 by omega] using Nat.dvd_sub (root hb) (root ha)

/-- A key records the norm of the Gaussian coefficient, one root
modulo k, octants and a dyadic interval. This bound does not
require a restriction on the prime exponents of k. -/
theorem power_count {e T : ℕ} (he₂ : 2 ≤ e) (hk : 0 < k) :
    (powers squarePlusOne T k e).card ≤
      16 * 8^(e/2) * k.divisors.card^2 * (Nat.log 2 T+1) := by
  let S := powers squarePlusOne T k e
  have chooseFactors (n : ℕ) (hn : n ∈ S) : ∃ w z : GaussianInt,
      point n = w*z^e ∧ 0 < w.norm ∧ w.norm ∣ (k:ℤ) := by
    obtain ⟨_,t,he⟩ := mem_filter.mp hn
    exact power_encoding he₂ he
  choose! w z he hp hd using chooseFactors
  let R := classes squarePlusOne k
  let O := (univ : Finset (Bool × Bool × Bool))
  let V := (univ : Finset (Fin (e/2) → Bool × Bool × Bool))
  let L := range (Nat.log 2 T+1)
  let key (n : ℕ) := ((w n).norm.natAbs,n%k,sector (w n),directions e (z n),Nat.log 2 n)
  have hi : S.card ≤ (k.divisors ×ˢ R ×ˢ O ×ˢ V ×ˢ L).card := by
    apply card_le_card_of_injOn key
    · intro n hn
      obtain ⟨hw,t,ht⟩ := mem_filter.mp hn
      have hr : n%k ∈ R :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),n,rfl,t^e,ht⟩
      have hg : (w n).norm.natAbs ∣ k := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr (hd n hn)
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,hk.ne'⟩,
        mem_product.mpr ⟨hr,mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩⟩⟩⟩
      change Nat.log 2 n ≤ Nat.log 2 T
      exact Nat.log_mono_right (mem_Icc.mp hw).2
    intro a ha b hb hh
    simp only [key,Prod.mk.injEq] at hh
    obtain ⟨hm,hr,hw,hz,hl⟩ := hh
    have hn : (w a).norm = (w b).norm := by
      rw [← Int.natAbs_of_nonneg (hp a ha).le,hm,Int.natAbs_of_nonneg (hp b hb).le]
    have ha' : w a ∣ point a := ⟨_,he a ha⟩
    have hb' : w b ∣ point b := ⟨_,he b hb⟩
    have eq : w a = w b :=
      same_divisor ha' hb' hn (hp a ha) hw ((hd a ha).trans (Nat.modEq_iff_dvd.mp hr))
    have he' := he b hb
    rw [← eq] at he'
    exact same_power_input he₂ (hp a ha) hz (he a ha) he'
      (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1 hl
  apply hi.trans
  have ho : O.card = 8 := by simp [O]
  have hv : V.card = 8^(e/2) := by simp [V]
  simp only [L,card_product,ho,hv,card_range]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (classes_bound hk))).trans
  exact le_of_eq (by ring)
theorem cube_count (hk : 0 < k) :
    (cubeFibre squarePlusOne K k).card ≤
      128 * k.divisors.card^2 * (Nat.log 2 (K^3)+1) :=
  power_count (e := 3) (by decide) hk

end NumberTheory.Counting.RadicalValues
