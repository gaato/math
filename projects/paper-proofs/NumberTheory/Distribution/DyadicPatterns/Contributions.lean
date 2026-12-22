module

public import NumberTheory.Distribution.DyadicPatterns.Prescribe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separating the forced contribution from the residual valuation
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


namespace Selection

variable {l k J H B x i q n : ℕ} {s : Finset ℕ} {E : ℕ → ℕ}
  {S : Selection l (2^k) J H B} {a : ℕ → Bool}

structure Retained (S : Selection l (2^k) J H B) (a : ℕ → Bool) (q : ℕ)
    (s : Finset ℕ) (E : ℕ → ℕ) : Prop where
  contains : ∀ i ∈ grid l J, S.p i ∈ s
  deep : ∀ i ∈ grid l J, S.exponent a q i ≤ E (S.p i)

theorem unit_eq (hi : i ∈ grid l J) :
    (S.exponent a q i:ℝ) / S.p i = S.units a q i := by
  have hp : 0 < (S.p i:ℝ) := by exact_mod_cast (S.prime i hi).pos
  rw [exponent,Nat.cast_mul,mul_div_cancel_left₀ _ hp.ne']

theorem lower (hc : S.Retained a q s E) (hf : S.Forced a q x) (hi : i ∈ grid l J) :
    (S.units a q i:ℝ) ≤ cappedSum s E (argument (2^k) J x i (a i)) := by
  rw [← unit_eq hi,cappedSum]
  refine le_trans ?_ (single_le_sum (f := fun p =>
    (cap (E p) p (argument (2^k) J x i (a i)):ℝ) / p)
    (fun _ _ => by positivity) (hc.contains i hi))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((le_cap (hc.deep i hi)).mpr (hf.2 i hi))) (by positivity)

theorem first (hq : 0 < q) (hf : S.Forced a q x) (hi : i ∈ grid l J) :
    S.p i ∣ argument (2^k) J x i (a i) := by
  have hp := (S.prime i hi).pos
  have he : 0 < S.exponent a q i := Nat.mul_pos hp (pow_pos hq _)
  exact (dvd_pow_self _ he.ne').trans (hf.2 i hi)

theorem upper (hc : S.Retained a q s E) {b : ℕ}
    (hb : ∀ i ∈ grid l J, S.p i ∣ n → S.units a q i ≤ b) :
    cappedSum s E n ≤ excess s E (S.assigned a q) n + (l*2^J+1:ℝ)*b := by
  let f (i p : ℕ) : ℝ := if S.p i = p then if p ∣ n then
      (S.exponent a q i:ℝ)/p else 0 else 0
  have hp (p : ℕ) :
      (cap (E p) p n:ℝ)/p ≤ (↑(cap (E p) p n - S.assigned a q p):ℝ)/p +
        ∑ i ∈ grid l J, f i p := by
    by_cases hd : p ∣ n
    · have he : ∑ i ∈ grid l J, f i p = (S.assigned a q p:ℝ)/p := by
        simp only [f,hd,↓reduceIte,assigned,Nat.cast_sum,sum_div,Nat.cast_ite,Nat.cast_zero,ite_div,
          zero_div]
      rw [he,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast
        (show cap (E p) p n ≤ cap (E p) p n - S.assigned a q p + S.assigned a q p by omega))
          (by positivity)
    have he : cap (E p) p n = 0 :=
      by_contra fun h => hd ((dvd_pow_self _ h).trans (cap_dvd ..))
    simp [f,he,hd]
  refine le_trans (sum_le_sum (s := s) fun p _ => hp p) ?_
  rw [sum_add_distrib,sum_comm (s := s) (t := grid l J)]
  apply add_le_add le_rfl
  apply le_trans (sum_le_card_nsmul _ _ (b:ℝ) ?_)
  · simp [grid]
  intro i hi
  rw [sum_eq_single_of_mem (S.p i) (hc.contains i hi)
    (fun p _ hn => ite_eq_right (Ne.symm hn))]
  by_cases hd : S.p i ∣ n
  · simp only [hd,↓reduceIte,unit_eq hi]
    exact Nat.cast_le.mpr (hb i hi hd)
  simp [hd]

theorem other (hc : S.Retained a q s E) (hq : 0 < q) (hf : S.Forced a q x)
    (hj : J ≤ H) (hi : i ∈ grid l J) :
    let n := argument (2^k) J x i (!a i)
    cappedSum s E n ≤ excess s E (S.assigned a q) n +
      (l*2^J+1:ℝ)*q^rank (l*2^J) i S.f (a i) := by
  dsimp only
  rw [← Nat.cast_pow]
  apply upper hc
  intro b hb hd
  have hr := S.earlier hj hb hi x (a i) (a b) (fun he => congrArg a he.symm) (first hq hf hb) hd
  exact Nat.pow_le_pow_right hq hr

theorem fine (hc : S.Retained a q s E) (hq : 0 < q) (hf : S.Forced a q x)
    {h v : ℕ} (hj : J < h) (hv : v ∈ grid l h) (hn : ¬2 ∣ v)
    (hH : 16 * load l J q ≤ H) :
    let n := argument (2^k) h x v true
    cappedSum s E n ≤ excess s E (S.assigned a q) n + h/16 := by
  dsimp only
  by_cases hh : h ≤ H
  · have hu := upper (n := argument (2^k) h x v true) hc (b := 0)
      (fun i hi hd => (S.avoids hj hh hi hv hn x (a i) (first hq hf hi) hd).elim)
    simp only [Nat.cast_zero,mul_zero,add_zero] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  refine (upper hc (b := peak l J q) (fun i hi _ => strength_le hi _ _ hq)).trans
    (add_le_add le_rfl ?_)
  have hl : 16 * load l J q ≤ h := hH.trans (le_of_not_ge hh)
  rw [le_div_iff₀' (by norm_num)]
  exact_mod_cast hl

end Selection

end NumberTheory.Distribution.DyadicPatterns
