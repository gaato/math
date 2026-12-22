module

public import ArithmeticDerivative.Conjectures.CollisionRates.Limits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Growth and gap exponents at the same collisions

The two logarithmic normalizations agree in the limit when the
input ratio tends to one. The larger input makes the upper bound
of one valid at every step.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision

open Real Filter Topology

/-- Logarithmic size of the difference relative to the larger input. -/
def gapExponent (a b : ℕ) : ℝ := log ↑(b - a : ℕ) / log b

/-- Logarithmic size of the common divisor relative to the larger input. -/
def gcdExponent (a b : ℕ) : ℝ := log ↑(a.gcd b) / log b

theorem gcdExponent_le_gapExponent {a b : ℕ} (hab : a < b) :
    gcdExponent a b ≤ gapExponent a b := by
  have hb : 0 < b := by omega
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  exact div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right a hb))
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hd))) (log_natCast_nonneg _)

theorem gapExponent_le_one {a b : ℕ} (hab : a < b) : gapExponent a b ≤ 1 :=
  div_le_one_of_le₀ (log_le_log (Nat.cast_pos.mpr (by omega : 0 < b - a))
    (Nat.cast_le.mpr (Nat.sub_le b a))) (log_natCast_nonneg _)

theorem gapExponent_nonneg (a b : ℕ) : 0 ≤ gapExponent a b :=
  div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

variable {d : ℕ → ℤ} {m a b : ℕ → ℕ} {r θ : ℝ}

theorem log_ratio_of_close (ha : Tendsto a atTop atTop)
    (hab : ∀ i, 1 < a i ∧ a i < b i)
    (ht : Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1)) :
    Tendsto (fun i => log (b i) / log (a i)) atTop (𝓝 1) := by
  have hl := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ha)
  have he := ((ht.log one_ne_zero).div_atTop hl).const_add 1
  rw [add_zero] at he
  refine he.congr fun i => ?_
  obtain ⟨h,h'⟩ := hab i
  have ha' : 0 < (a i : ℝ) := by exact_mod_cast (show 0 < a i by omega)
  have hb' : 0 < (b i : ℝ) := by exact_mod_cast (show 0 < b i by omega)
  have hh := log_pos (show (1:ℝ) < a i by exact_mod_cast h)
  simp only [Function.comp_def, log_div hb'.ne' ha'.ne']
  field_simp
  ring

theorem RateSequence.gap_normalization (s : RateSequence d m r a b)
    (ht : Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 θ)) :
    Tendsto (fun i => log ↑(b i - a i : ℕ) / log (a i)) atTop (𝓝 θ) := by
  have he := ht.mul (log_ratio_of_close s.2.1
    (fun i => ⟨(s.1 i).1, (s.1 i).2.1⟩) s.2.2.1)
  rw [mul_one] at he
  refine he.congr fun i => ?_
  have hb := log_pos (show (1:ℝ) < b i by exact_mod_cast ((s.1 i).1.trans (s.1 i).2.1))
  exact div_mul_div_cancel₀ hb.ne'

/-- Retain all the conditions on the rates, output and prescribed gap divisors. -/
def JointLimit (d : ℕ → ℤ) (m : ℕ → ℕ) (r θ : ℝ) : Prop :=
  ∃ a b : ℕ → ℕ, RateSequence d m r a b ∧
    Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 θ)

theorem JointLimit.variable (h : JointLimit d m r θ) : VariableGapLimit d m r := by
  obtain ⟨a, b, h, _⟩ := h
  exact ⟨a, b, h⟩

theorem JointLimit.exponent_mem (h : JointLimit d m r θ) : θ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, b, h, ht⟩ := h
  exact ⟨ge_of_tendsto' ht (fun _ => gapExponent_nonneg ..),
    le_of_tendsto' ht (fun i => gapExponent_le_one (h.1 i).2.1)⟩

theorem gapExponent_scaled (n c : ℕ) :
    gapExponent (c*n) (c*(n+1)) = log c / log ↑(c*(n+1) : ℕ) := by
  unfold gapExponent
  rw [show c*(n+1) - c*n = c by rw [mul_add, mul_one, Nat.add_sub_cancel_left]]

/-- Keep any additional condition on the actual difference during the
diagonal choice. In particular the difference may be fixed exactly. -/
theorem gap_sequences {P : ℕ → ℕ → Prop}
    (h : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n c, RateHit d (m i) i r ε n c ∧
      |log c / log ↑(c*(n+1) : ℕ) - θ| < ε ∧ P i c) :
    ∃ a b : ℕ → ℕ, RateSequence d m r a b ∧
      Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 θ) ∧
      ∀ i, P i (b i - a i) := by
  let e (i : ℕ) := ((i : ℝ) + 1)⁻¹
  have he : Tendsto e atTop (𝓝 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ht
  choose n c g ht hp using fun i => h i (e i) (by unfold e; positivity)
  refine ⟨_, _, rateSequence_of_hits he g, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq, gapExponent_scaled]; exact (ht i).le) he)
  · intro i
    rw [mul_add, mul_one, Nat.add_sub_cancel_left]
    exact hp i

theorem JointLimit.of_hits
    (h : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n c, RateHit d (m i) i r ε n c ∧
      |log c / log ↑(c*(n+1) : ℕ) - θ| < ε) : JointLimit d m r θ := by
  obtain ⟨a,b,s,ht,_⟩ := gap_sequences (d := d) (m := m) (r := r) (θ := θ)
    (P := fun _ _ => True) (by simpa using h)
  exact ⟨a,b,s,ht⟩

end ArithmeticDerivative.Collision
