module

public import NumberTheory.Distribution.DyadicPatterns.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer exponents for a prescribed sequence of tests

A prime attached to a successful offset can hurt another success
in only one direction. The direction reverses for two failures.
Give each offset strength q^(rank+1), so even the sum of all earlier
terms is small compared to the current one.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l J H B k i b : ℕ} {T β : ℝ}

def argument (u h x i : ℕ) (on : Bool) :=
  u*(2^h*x+i) + if on then 0 else 2^h

def rank (M i : ℕ) (f a : Bool) := if a = f then M-i else i

def strength (M q i : ℕ) (f a : Bool) := q^(rank M i f a + 1)
def peak (l J q : ℕ) := q^(l*2^J+1)
def load (l J q : ℕ) := (l*2^J+1) * peak l J q

theorem rank_le (hi : i ∈ grid l J) (f a : Bool) : rank (l*2^J) i f a ≤ l*2^J := by
  unfold rank
  split
  · exact Nat.sub_le _ _
  exact mem_grid.mp hi

theorem strength_le (hi : i ∈ grid l J) (f a : Bool) {q : ℕ} (hq : 0 < q) :
    strength (l*2^J) q i f a ≤ peak l J q :=
  Nat.pow_le_pow_right hq (Nat.succ_le_succ (rank_le hi f a))

theorem gain {M q : ℕ} (hT : 0 < T) (hq : 0 < q) (h : T+(M+1:ℝ) ≤ β*q)
    (i : ℕ) (f a : Bool) :
    T + (M+1:ℝ) * q^rank M i f a ≤ β * strength M q i f a := by
  have h₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ := mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans h₀) (rank M i f a))
  rw [add_mul,mul_assoc] at h₁
  rw [strength,pow_succ',Nat.cast_mul,Nat.cast_pow]
  exact le_trans (add_le_add_left (le_mul_of_one_le_right hT.le (one_le_pow₀ h₀)) _) h₁

namespace Selection

variable (S : Selection l (2^k) J H B)

theorem earlier (hh : J ≤ H) (hb : b ∈ grid l J) (hi : i ∈ grid l J)
    (x : ℕ) (a e : Bool) (hc : b = i → a = e)
    (hx : S.p b ∣ argument (2^k) J x b e) (hy : S.p b ∣ argument (2^k) J x i (!a)) :
    rank (l*2^J) b S.f e < rank (l*2^J) i S.f a := by
  have h : 2^k*b + (if e then 0 else 2^J) ≡
      2^k*i + (if !a then 0 else 2^J) [MOD S.p b] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
    simp only [argument,mul_add,add_assoc] at h
    exact h.add_left_cancel' _
  have hbi := mem_grid.mp hb
  have hii := mem_grid.mp hi
  have hp := (Nat.mul_le_mul_left l
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh)).trans_lt (S.big b hb)
  have hu := (odd_unit (S.prime b hb) (S.odd b hb)).pow_right k
  have hn : 2^k*b ≡ 2^k*i [MOD S.p b] → b = i :=
    fun h => (h.cancel_left_of_coprime hu).eq_of_lt_of_lt (hbi.trans_lt hp) (hii.trans_lt hp)
  by_cases he : a = e
  · subst e
    cases a
    · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte,add_zero] at h
      have ho := (S.directed b hb).order (a := i) (b := b) ⟨hii,hbi,h.symm⟩
      cases hf : S.f <;> simp [hf,rank] at ho ⊢ <;> omega
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,add_zero] at h
    have ho := (S.directed b hb).order (a := b) (b := i) ⟨hbi,hii,h⟩
    cases hf : S.f <;> simp [hf,rank] at ho ⊢ <;> omega
  have hei : e = (!a) := by cases a <;> cases e <;> simp_all
  rw [hei] at h
  have hbi' := hn (h.add_right_cancel' _)
  exact (he (hc hbi')).elim

theorem avoids {h v : ℕ} (hj : J < h) (hh : h ≤ H)
    (hb : b ∈ grid l J) (hv : v ∈ grid l h) (hn : ¬2 ∣ v)
    (x : ℕ) (a : Bool) (hx : S.p b ∣ argument (2^k) J x b a) :
    ¬S.p b ∣ argument (2^k) h x v true := by
  intro hy
  have hl := scaled (mem_grid.mp hb) hj.le
  have h₂ : 2 ∣ 2^(h-J)*b := (dvd_pow_self 2 (by omega : h-J ≠ 0)).mul_right b
  have hf : 2^k*v ≡ 2^k*(2^(h-J)*b) + (if a then 0 else 2^h) [MOD S.p b] := by
    have hr := (Nat.modEq_zero_iff_dvd.mpr hy).trans
      (Nat.modEq_zero_iff_dvd.mpr (hx.mul_left (2^(h-J)))).symm
    simp only [argument,↓reduceIte,add_zero,mul_add,mul_ite,mul_zero,
      ← pow_add,Nat.sub_add_cancel hj.le] at hr
    rw [mul_left_comm (2^(h-J)) (2^k),mul_left_comm (2^(h-J)) (2^k),
      ← mul_assoc (2^(h-J)) (2^J),← pow_add,Nat.sub_add_cancel hj.le,add_assoc] at hr
    exact hr.add_left_cancel' _
  cases a
  · exact hn ((S.directed b hb).fine hj hh ⟨mem_grid.mp hv,hl,hf⟩ h₂)
  simp only [↓reduceIte,add_zero] at hf
  have hp := (Nat.mul_le_mul_left l
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh)).trans_lt (S.big b hb)
  have hu := (odd_unit (S.prime b hb) (S.odd b hb)).pow_right k
  exact hn (((hf.cancel_left_of_coprime hu).eq_of_lt_of_lt ((mem_grid.mp hv).trans_lt hp)
    (hl.trans_lt hp)).symm ▸ h₂)

end Selection

end NumberTheory.Distribution.DyadicPatterns
