module

public import ArithmeticDerivative.Pasten.Imbalance
public import ArithmeticDerivative.Pasten.HalfLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact test at every possible obstruction to half loss
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

open Real

variable {a b x q j c : ℕ} {δ ε η τ : ℝ}

theorem Layout.reverse {x y z : ℕ} (t : Layout a b x y z) : Layout b a x y z :=
  ⟨t.posX,t.posY,t.posZ,t.xy,t.xz,t.yz,by rw [mul_comm b,add_comm b,t.prod],
    by rw [add_comm b,t.sum],by rw [add_comm b]; exact t.top,
    fun P h₁ h₂ h₃ => t.terms P h₂ h₁ (by rwa [add_comm])⟩

theorem Neighbours.layout_of_unit (h : Neighbours x q j)
    (hm : max x (q^j) = a+b) (hu : a = 1 ∨ b = 1) : Layout a b x (q^j) 1 := by
  obtain ⟨b',_,_,t,hm'⟩ := h.layout
  rcases hu with rfl|rfl
  · rwa [show b = b' by omega]
  · rw [show a = b' by omega]
    exact t.reverse

private theorem imbalance_of_log (hc : 0 < c) (hq : 0 < q) (hτ : 0 < τ)
    (hu : τ ≤ 1/2) (hv : τ ≤ η) (hC : threshold τ ≤ log c)
    (hl : log ↑(radical x : ℕ) + η * log c < log q) :
    8 * Nat.log 2 c * radical x ≤ q := by
  have hp := Nat.radical_pos x
  have hH := (max_le_iff.mp hC).1
  have hH' : 0 < log c := by linarith
  have h₁ := Nat.pow_log_le_self 2 hc.ne'
  have h₂ := log_le_log (by positivity : (0:ℝ) < ↑(2^Nat.log 2 c : ℕ)) (Nat.cast_le.mpr h₁)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h₂
  have h₃ : (Nat.log 2 c:ℝ) ≤ 2 * log c := by
    linarith only [h₂,mul_le_mul_of_nonneg_left one_le_two_log_two
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 c))]
  have h₄ : (4:ℝ) ≤ (cutoff τ).factorial :=
    calc
      (4:ℝ) ≤ 3 / τ := (le_div_iff₀ hτ).mpr (by linarith)
      _ ≤ cutoff τ := Nat.le_ceil _
      _ ≤ (↑(cutoff τ).factorial:ℝ) := Nat.cast_le.mpr (Nat.self_le_factorial _)
  have h₅ : 8 * (Nat.log 2 c:ℝ) ≤ 4 * (↑(cutoff τ).factorial:ℝ) * log c := by
    linarith only [h₃,mul_le_mul_of_nonneg_right h₄ hH'.le]
  have h₆ : log (4 * (↑(cutoff τ).factorial:ℝ) * log c * ↑(radical x : ℕ)) < log q := by
    rw [log_mul (by positivity) (by positivity)]
    linarith only [hl,prefactor hτ hC,mul_le_mul_of_nonneg_right hv hH'.le]
  have h₇ := (log_lt_log_iff (by positivity) (by positivity)).mp h₆
  exact_mod_cast ((mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α := ℝ)
    (radical x : ℕ))).trans h₇.le)

/-- The free parameter η can be arbitrarily close to 2ε. A failure
forces a unit term, a small radical and a computable exact minimum. -/
theorem half_or_exact (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (hδ : 0 ≤ δ) (hη : 0 < η) (hε : η < 2*ε)
    (hc : threshold (min (min ((2*ε-η)/4) (1/2)) η) ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    (∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε)) ∨
    ∃ x q j : ℕ, Neighbours x q j ∧ Layout a b x (q^j) 1 ∧
      log ↑(radical x : ℕ) + η*log ↑(a+b : ℕ) < log q ∧
      energy a b = ↑(minDigit x (powerCoeff q j)) := by
  let τ := min (min ((2*ε-η)/4) (1/2)) η
  have ht : 0 < τ := lt_min (lt_min (by linarith) (by norm_num)) hη
  have hu : τ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hv : τ ≤ (2*ε-η)/4 := (min_le_left _ _).trans (min_le_left _ _)
  by_cases hbal : ∀ x q j : ℕ, Neighbours x q j → max x (q^j) = a+b →
      radical x < q → (a = 1 ∨ b = 1) →
      log q ≤ log ↑(radical x : ℕ) + η*log ↑(a+b : ℕ)
  · left
    obtain ⟨e,he,hs,hl⟩ := half_of_balance ha hb hab h hδ (show 0 < 2*τ by positivity) hη.le
      (by rw [show 2*τ/2 = τ by ring]; exact hc) hr hbal
    refine ⟨e,he,hs,hl.trans_le (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith))⟩
    exact_mod_cast (show 1 ≤ a+b by omega)
  right
  push Not at hbal
  obtain ⟨x,q,j,hn,hm,_,hone,hl⟩ := hbal
  have t := hn.layout_of_unit hm hone
  exact ⟨x,q,j,hn,t,hl,hn.exact_of_imbalance ha hb t
    (imbalance_of_log (by omega) hn.1.pos ht hu (min_le_right _ _) hc hl)⟩

/-- Once c is large, half transfer is equivalent to testing the
forced digit on each prime-power layout with a unit term. The test
is vacuous for every other triple. -/
theorem energy_lt_iff_digit (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hc : threshold (min (ε/4) (1/2)) ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    (∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε)) ↔
    ∀ x q j : ℕ, Neighbours x q j → Layout a b x (q^j) 1 →
      (minDigit x (powerCoeff q j):ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε) := by
  constructor
  · rintro ⟨_,_,hs,he⟩ x q j hn t
    exact lt_of_le_of_lt (Nat.cast_le.mpr (hn.content_lower ha hb t hs)) he
  intro hd
  have hl : min (min ((2*ε-ε)/4) (1/2)) ε = min (ε/4) (1/2) := by
    rw [show 2*ε-ε = ε by ring,min_eq_left (a := min (ε/4) (1/2))
      ((min_le_left _ _).trans (by linarith))]
  rcases half_or_exact ha hb hab h hδ hε (show ε < 2*ε by linarith) (by rwa [hl]) hr with
    he|⟨x,q,j,hn,t,_,he⟩
  · exact he
  exact ⟨_,he,energy_le_iff.mp he.le,hd x q j hn t⟩

end ArithmeticDerivative.Pasten
