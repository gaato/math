module

public import NumberTheory.Correlations.PowerSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp separation in the presence of a composite prime power
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Real Filter Topology

variable {p q e f a b M : ℕ}

/-- Order the shifts by size. Their prime bases can be in either order. -/
structure CompositePair (M a b : ℕ) : Prop where
  left : IsPrimePow a
  right : IsPrimePow b
  lt : a < b
  le : b ≤ M
  composite : ¬ (a.Prime ∧ b.Prime)

/-- Separate different bases from successive increments of one base.
Order by base in the first alternative and by exponent in the second. -/
theorem CompositePair.split (h : CompositePair M a b) :
    (∃ p : ℕ, p.Prime ∧ p^2 ≤ M ∧ 2 / (p:ℝ)^4 < |coefficient a - coefficient b|) ∨
      ∃ p e f : ℕ, p.Prime ∧ 0 < e ∧ e < f ∧ a = p^e ∧ b = p^f := by
  obtain ⟨ha,hb,hab,hM,hc⟩ := h
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  obtain ⟨q,f,hq,hf,rfl⟩ := (isPrimePow_nat_iff b).mp hb
  have h₁ := hab.le.trans hM
  have hv : 2 ≤ e ∨ 2 ≤ f := by
    by_contra! h
    rw [show e = 1 by omega,show f = 1 by omega,pow_one,pow_one] at hc
    exact hc ⟨hp,hq⟩
  rcases lt_trichotomy p q with hlt|rfl|hlt
  · refine .inl ⟨p,hp,?_,(bases_strict hp hq hlt he f).trans_le (le_abs_self _)⟩
    rcases hv with hv|hv
    · exact (Nat.pow_le_pow_right hp.pos hv).trans h₁
    exact (Nat.pow_le_pow_left hlt.le 2).trans ((Nat.pow_le_pow_right hq.pos hv).trans hM)
  · have hef : e < f := lt_of_not_ge fun h => hab.not_ge (Nat.pow_le_pow_right hp.pos h)
    exact .inr ⟨p,e,f,hp,he,hef,rfl,rfl⟩
  rw [abs_sub_comm]
  refine .inl ⟨q,hq,?_,(bases_strict hq hp hlt hf e).trans_le (le_abs_self _)⟩
  rcases hv with hv|hv
  · exact (Nat.pow_le_pow_left hlt.le 2).trans ((Nat.pow_le_pow_right hp.pos hv).trans h₁)
  exact (Nat.pow_le_pow_right hq.pos hv).trans hM

theorem last_gain (hp : p.Prime) (hef : e < f) :
    gain p f ≤ coefficient (p^f) - coefficient (p^e) := by
  cases f with
  | zero => omega
  | succ f =>
    have hl := coefficient_mono (pow_dvd_pow p (show e ≤ f by omega))
    apply le_trans _ (sub_le_sub_left hl _)
    rw [pow_succ' p f,prime_increment hp (pow_ne_zero f hp.ne_zero),
      Nat.factorization_pow_self hp]

/-- For exponents at least three, the last increment alone exceeds
twice the inverse square of the search cutoff. -/
private theorem high_power (hp : p.Prime) (hef : e < f) (hf : 3 ≤ f) (hm : p^f ≤ M) :
    2 / (M:ℝ)^2 < coefficient (p^f) - coefficient (p^e) := by
  apply lt_of_lt_of_le _ (last_gain hp hef)
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₂ := sub_pos.mpr h₁
  have hn := hp.pos
  have hM := (pow_pos hn f).trans_le hm
  have hlo : 2*(p:ℝ)^2 ≤ (p:ℝ)^f := by
    exact_mod_cast (calc
      2*p^2 ≤ p*p^2 := Nat.mul_le_mul_right _ hp.two_le
      _ = p^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hn hf)
  have hhi : (p:ℝ)^f ≤ M := by exact_mod_cast hm
  have hs : 2*(p:ℝ)^(f+2) ≤ (M:ℝ)^2 := by
    rw [pow_add,mul_left_comm,sq (M:ℝ)]
    exact mul_le_mul hhi (hlo.trans hhi) (by positivity) (by positivity)
  rw [gain,div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((p:ℝ)-1)*(2*(p:ℝ)^(f+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs h₂.le
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem square_increment (hp : p.Prime) :
    |coefficient p - coefficient (p^2)| = gain p 2 := by
  rw [abs_sub_comm,sq,prime_increment hp hp.ne_zero,hp.factorization_self,
    abs_of_pos (gain_pos hp _)]

/-- Only a prime and its square can compete at the scale of the minimum. -/
theorem CompositePair.square_of_close (h : CompositePair M a b)
    (hs : |coefficient a - coefficient b| ≤ 2/(M:ℝ)^2) : a.Prime ∧ b = a^2 := by
  rcases h.split with ⟨p,hp,hm,hl⟩|⟨p,e,f,hp,he,hef,rfl,rfl⟩
  · have hn := hp.pos
    apply False.elim (hl.not_ge (hs.trans ?_))
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show (p:ℝ)^4 = ((p:ℝ)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 2
  rw [abs_sub_comm] at hs
  have hsmall : f < 3 := lt_of_not_ge fun hf =>
    hs.not_gt ((high_power hp hef hf h.le).trans_le (le_abs_self _))
  rw [show e = 1 by omega,show f = 2 by omega,pow_one]
  exact ⟨hp,rfl⟩

theorem CompositePair.strict (h : CompositePair M a b) :
    1/(M:ℝ)^2 < |coefficient a - coefficient b| := by
  have hm : 0 < M := (Nat.zero_le a).trans_lt (h.lt.trans_le h.le)
  by_cases hs : |coefficient a - coefficient b| ≤ 2/(M:ℝ)^2
  · obtain ⟨hp,rfl⟩ := h.square_of_close hs
    have hh : (a:ℝ)^2 ≤ M := by exact_mod_cast h.le
    have hx : (1:ℝ) < a := by exact_mod_cast hp.one_lt
    have hn := hp.pos
    have hz : (a:ℝ)^4 ≤ (M:ℝ)^2 := by
      rw [show (a:ℝ)^4 = ((a:ℝ)^2)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) hh 2
    rw [square_increment hp,gain,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left hz (sub_pos.mpr hx).le).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  exact (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (M:ℝ)^2)).trans (lt_of_not_ge hs)

/-- The strict lower bound in the manuscript, with no ordering convention. -/
theorem composite_separation_strict (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b) (hc : ¬(a.Prime ∧ b.Prime)) :
    1/(M:ℝ)^2 < |coefficient a - coefficient b| := by
  rcases hne.lt_or_gt with hl|hl
  · exact CompositePair.strict ⟨ha,hb,hl,hbM,hc⟩
  rw [abs_sub_comm]
  exact CompositePair.strict ⟨hb,ha,hl,haM,fun h => hc h.symm⟩

private theorem prime_six (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    6/(q:ℝ)^4 ≤ |coefficient p - coefficient q| := by
  by_cases hd : p+2 ≤ q
  · have hg : (p:ℝ)+2 ≤ q := by exact_mod_cast hd
    exact (div_le_div_of_nonneg_right (by linarith only [hg]) (by positivity)).trans
      ((prime_separation hp hq hlt).trans (le_abs_self _))
  -- The only consecutive primes are 2 and 3.
  have h₂ : p = 2 := by
    by_contra h
    have hp₂ := hp.two_le
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
    omega
  have h₃ : q = 3 := by omega
  rw [← sub_sub_sub_cancel_right (coefficient p) (coefficient q) (coefficient 1),
    prime_shift hp,prime_shift hq,h₂,h₃]
  norm_num

/-- A factor of three over the general estimate for separate bases.
The small prime gap and the presence of a composite are treated separately. -/
theorem power_separation_six (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b) :
    6/(M:ℝ)^4 ≤ |coefficient a - coefficient b| := by
  by_cases h : a.Prime ∧ b.Prime
  · rcases hne.lt_or_gt with hlt | hlt
    · have hb' := hb.pos
      exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hbM) 4)) (prime_six h.1 h.2 hlt)
    rw [abs_sub_comm]
    have ha' := ha.pos
    exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr haM) 4)) (prime_six h.2 h.1 hlt)
  have hM : (3:ℝ) ≤ M := by
    have := ha.two_le
    have := hb.two_le
    exact_mod_cast (show 3 ≤ M by omega)
  have hm : (0:ℝ) < M := by linarith
  refine le_trans ?_ (composite_separation_strict ha hb haM hbM hne h).le
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,show (M:ℝ)^4 = (M:ℝ)^2 * (M:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- The coarser bound used for fourth-order limits. -/
theorem composite_separation (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b) (hc : ¬(a.Prime ∧ b.Prime)) :
    1 / (8*(M:ℝ)^3) ≤ |coefficient a - coefficient b| := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hm' := zero_lt_one.trans_le hm
  apply le_trans _ (composite_separation_strict ha hb haM hbM hne hc).le
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (M:ℝ)),sq_nonneg (M:ℝ)]

/-- Bounded fourth-power scaled gaps between prime powers must be
between primes once the search range is large. -/
theorem close_are_prime (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hne : a ≠ b)
    (h : (M:ℝ)^4 * |coefficient a - coefficient b| < (M:ℝ)/8) :
    a.Prime ∧ b.Prime := by
  by_contra hc
  have hm : 0 < M := by omega
  have hl := composite_separation ha hb haM hbM hne hc
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ (M:ℝ)^4 by positivity)
  rw [show (M:ℝ)^4 * (1/(8*(M:ℝ)^3)) = (M:ℝ)/8 by field_simp] at ht
  exact h.not_ge ht

end NumberTheory.Correlations
