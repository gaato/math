module

public import NumberTheory.ValuationEquations.Records
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Prescribing a target residue while keeping every index

A large gap between the old indices and a change in a high digit
prevents any new index from entering.
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

open Finset

variable {p q m r R T : ℕ}

private theorem small (hp : 1 < p) (hT : T < p^m * p^m)
    (he : Eligible p (T:ℤ) r) : r < m+m := by
  have hu := he.pos hp (by omega)
  have hv : p^r < p^(m+m) := by
    rw [pow_add]
    unfold step at hu
    omega
  exact (Nat.pow_lt_pow_iff_right hp).mp hv

/-- Changing the target above digit m preserves the indices if the
original target lies below m and the new one has at most 2m digits. -/
theorem stable (hp : 1 < p) (hr : R < m) (hT : T < p^m * p^m)
    (hd : (p:ℤ)^m ∣ (T:ℤ)-R) : levels p T = levels p R := by
  ext r
  constructor
  · intro he
    have h := (mem_levels hp).mp he
    have hl : r < m := by
      by_contra! hmr
      have hs := small hp hT h
      have hd' := dvd_sub hd ((pow_dvd_pow _ hmr).trans h.1)
      rw [sub_sub_sub_cancel_left,← Int.natCast_sub (hr.trans_le hmr).le,
        ← Nat.cast_pow,Int.natCast_dvd_natCast] at hd'
      have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt (hr.trans_le hmr)) hd'
      have := twice_le_pow hp m
      omega
    exact (mem_levels hp).mpr (h.shift (by
      simpa using dvd_neg.mpr ((pow_dvd_pow _ hl).trans hd)))
  intro he
  have hl := (below hp he).trans hr
  exact (mem_levels hp).mpr (((mem_levels hp).mp he).shift ((pow_dvd_pow _ hl).trans hd))

/-- Prescribe an arbitrary residue modulo a number coprime to the base
and a lower bound, without changing the complete index set. -/
theorem prescribe (hp : 1 < p) (hq : 0 < q) (hc : p.Coprime q) (R b L : ℕ) :
    ∃ T : ℕ, L < T ∧ T ≡ b [MOD q] ∧ levels p T = levels p R ∧ (p:ℤ)^(R+1) ∣ (T:ℤ)-R := by
  let m := R+q+L+1
  have hn := Nat.zero_lt_of_lt hp
  have hq' : q+q ≤ p^m := by
    have := twice_le_pow hp m
    unfold m at *
    omega
  let y := Nat.chineseRemainder (hc.pow_left m) R b
  have hy : y.val < p^m*q :=
    Nat.chineseRemainder_lt_mul (hc.pow_left m) R b (pow_ne_zero _ hn.ne') hq.ne'
  have hlt : L < p^m := (show L < m by unfold m; omega).trans (Nat.lt_pow_self hp)
  have hshift : (p:ℤ)^m ∣ ((y.val+p^m*q:ℕ):ℤ)-R := by
    rw [← Nat.cast_pow,← Nat.modEq_iff_dvd]
    exact y.property.1.symm.trans (by simp [Nat.ModEq])
  refine ⟨y.val+p^m*q, hlt.trans_le ((Nat.le_mul_of_pos_right _ hq).trans
    (Nat.le_add_left _ _)),?_,stable hp (show R < m by unfold m; omega) ?_ hshift,
      (pow_dvd_pow _ (show R+1 ≤ m by unfold m; omega)).trans hshift⟩
  · exact (show y.val+p^m*q ≡ y.val [MOD q] by simp [Nat.ModEq]).trans y.property.2
  · have hb := Nat.mul_le_mul_left (p^m) hq'
    rw [Nat.mul_add] at hb
    omega

end NumberTheory.ValuationEquations
