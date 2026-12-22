module

public import NumberTheory.Distribution.DyadicPatterns.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed positive margin at every cell

Choosing the multiplier of the geometric sequence of strengths
large enough overcomes the biases, residuals and every interaction.
Finer points have negative bias growing faster than the tail cutoff.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l k J H B q x N i j : ℕ} {s : Finset ℕ} {E : ℕ → ℕ}
  {S : Selection l (2^k) J H B} {a : ℕ → Bool} {β A T : ℝ}

def margin (l J : ℕ) (A T : ℝ) := T + (l+2:ℝ) + J + level A J

def base (l J : ℕ) (A T β : ℝ) :=
  ⌈(margin l J A T + ((↑(l*2^J:ℕ):ℝ)+1))/β⌉₊ + 1

def cutoff (l J : ℕ) (A T β : ℝ) := J + 16 * load l J (base l J A T β)

theorem base_pos (l J : ℕ) (A T β : ℝ) : 0 < base l J A T β :=
  Nat.succ_pos _

theorem base_le (hβ : 0 < β) (l J : ℕ) (A T : ℝ) :
    margin l J A T + ((↑(l*2^J:ℕ):ℝ)+1) ≤ β * base l J A T β := by
  rw [← div_le_iff₀' hβ]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

def residual (S : Selection l (2^k) J H B) (a : ℕ → Bool) (q : ℕ)
    (s : Finset ℕ) (E : ℕ → ℕ) (x h v : ℕ) (b : Bool) :=
  excess s E (S.assigned a q) (argument (2^k) h x v b)

theorem coarse (hβ : 0 < β) (hβ' : β ≤ 1) (hA : 0 < A) (hT : 0 < T)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p)
    (hc : S.Retained a q s E) (hf : S.Forced a q x) (hJ : J ≤ H)
    (hq : 0 < q) (hb : margin l J A T + ((↑(l*2^J:ℕ):ℝ)+1) ≤ β*q)
    (hi : i ∈ grid l J) (hd : residual S a q s E x J i (!a i) < level A J)
    (N : ℕ) :
    if a i then T ≤ table β s E N J (2^k) (2^J*x+i)
    else table β s E N J (2^k) (2^J*x+i) ≤ -T := by
  rw [row_eq hs]
  have hlo := Selection.lower hc hf hi
  have hhi := Selection.other hc hq hf hJ hi
  have hm : 0 < margin l J A T := by unfold margin level; positivity
  have hg := gain hm hq hb i S.f (a i)
  rw [← Selection.units,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,margin] at hg
  have he := mul_le_mul_of_nonneg_left hlo hβ.le
  have hy := mul_le_of_le_one_left (Pair.capped_nonneg s E (argument (2^k) J x i (!a i))) hβ'
  have hu := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (S.units a q i)) hβ'
  obtain ⟨hl,hr⟩ := bias_bounds hf.1 hi N
  unfold residual at hd
  cases hb' : a i <;> simp only [hb',Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      at hlo hhi hd hg he hy ⊢
  · linarith only [hg,hhi,hd,he,hr,Nat.cast_nonneg (α := ℝ) J]
  linarith only [hg,hhi,hd,hu,hlo,hy,hl,Nat.cast_nonneg (α := ℝ) l]

theorem fine (hβ : 0 < β) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p)
    (hc : S.Retained a q s E) (hf : S.Forced a q x) (hq : 0 < q)
    (hH : 16 * load l J q ≤ H) (hJ : 16*(A+T) ≤ J)
    {h v : ℕ} (hh : J < h) (hv : v ∈ grid l h) (ho : ¬2 ∣ v)
    (hd : residual S a q s E x h v true < level A h) (N : ℕ) :
    table β s E N h (2^k) (2^h*x+v) ≤ -T := by
  rw [row_eq hs,bias_fine (Nat.zero_lt_of_lt hh) ho]
  have hhi := Selection.fine hc hq hf hh hv ho hH
  have he := mul_nonneg hβ.le (Pair.capped_nonneg s E (argument (2^k) h x v false))
  unfold residual level at hd
  linarith only [hhi,he,hd,hJ,(Nat.cast_lt.mpr hh : (J:ℝ) < h)]

theorem good_frequency {C : ℝ} (hC : UniformTail C)
    (hA : JointCutoff l C A)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (he : ∀ p ∈ s, E p ≤ N)
    (S : Selection l (2^k) J H B) (a : ℕ → Bool) (q j r : ℕ) :
    1/2 ≤ avg (Pair.modulus N s) (fun z =>
      bit (Good l j A (residual S a q s E (S.step a q*z+r)))) := by
  apply hA (Pair.pos N (fun _ h => (hs _ h).1))
  intro h v b T
  have hh := hC (F := S.assigned a q) hs
    (fun p hp => S.exact_step a q h (hs p hp).1 (hs p hp).2) he
    (argument (2^k) h r v b) T
  simpa only [residual,argument,mul_add,mul_assoc,add_assoc] using hh

end NumberTheory.Distribution.DyadicPatterns
