module

public import ArithmeticDerivative.Concentration.Windows.PatternTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive proportion of disjoint exact patterns

For all phases in a fixed positive compact interval, the estimate
is uniform over all masks of any fixed length. No assumption on
the odd residues of the grid step is needed.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


variable {m K l X j k : ℕ} {a t u ε : ℝ}

theorem scaled_low (m K : ℕ) (ha : topRate < a) (ht : 0 < t) (u : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k ≥ j, ∀ X : ℕ, t ≤ (X:ℝ)/size m a k →
      (X:ℝ)/size m a k ≤ u →
      ((offGrid (block m K a X) (2^(k-j))).card:ℝ) ≤ ε*scale m a k := by
  obtain ⟨C,hC,h⟩ := off_grid
  let A := (t * unitScale m)^(topRate/a)
  have hp : 0 < A := rpow_pos_of_pos (mul_pos ht (unit_pos m)) _
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (C*u/(ε*A^2)))] with j hj k hk X hl hh
  have hl' := (le_div_iff₀ (size_pos ..)).mp hl
  have hh' := (div_le_iff₀ (size_pos ..)).mp hh
  have hd : A*2^k ≤ (X:ℝ)^(topRate/a) := by
    have hr := rpow_le_rpow (mul_pos ht (size_pos ..)).le hl'
      (div_pos topRate_pos (topRate_pos.trans ha)).le
    rwa [mul_rpow ht.le (size_pos ..).le,size_rpow,base_theta ha,← mul_assoc,
      ← mul_rpow ht.le (unit_pos m).le] at hr
  have hv := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
    (Nat.cast_nonneg _)).trans ((h m K a ha.le X (k-j)).trans
      (mul_le_mul_of_nonneg_left hh' (by positivity)))
  have hb : C*u * (2:ℝ)^(k-j) ≤ ε*A^2*2^k := by
    rw [div_le_iff₀ (by positivity)] at hj
    have hz := mul_le_mul_of_nonneg_right hj (show 0 ≤ (2:ℝ)^(k-j) by positivity)
    rwa [mul_comm ((2:ℝ)^j),mul_assoc (ε*A^2),← pow_add,Nat.add_sub_of_le hk] at hz
  apply (mul_le_mul_iff_left₀ (show 0 < (A*2^k)^2 by positivity)).mp
  refine hv.trans ?_
  rw [size]
  have hs := mul_le_mul_of_nonneg_right hb (mul_pos (show 0 < (2:ℝ)^k by positivity)
    (scale_pos m a k)).le
  linarith only [hs]

private theorem thresholds (ha : topRate < a) (t u : ℝ) :
    ∃ T : ℝ, 0 < T ∧ -(log 4 * gamma a)*T < log t ∧ log (2*u) < log 4 * gamma a*T := by
  have hp := mul_pos log_four_pos (zero_lt_one.trans (gamma_gt ha))
  let B := 1 + |log t| + |log (2*u)|
  refine ⟨B/(log 4 * gamma a),div_pos (by unfold B; positivity) hp,?_⟩
  rw [neg_mul,mul_div_cancel₀ _ hp.ne']
  unfold B
  constructor <;> linarith [neg_le_abs (log t),le_abs_self (log (2*u)),
    abs_nonneg (log t),abs_nonneg (log (2*u))]

private theorem enough_room (hl : t ≤ (X:ℝ)/size m a k) (l P : ℕ) (ht : 0 < t)
    (hs : (l+P+1:ℝ)/(t/2) ≤ scale m a k) :
    t/2 * scale m a k ≤ (↑(X/2^k:ℕ):ℝ)-l-P := by
  have h : t * scale m a k < (↑(X/2^k:ℕ):ℝ)+1 := by
    have he : (X:ℝ) < (↑(X/2^k:ℕ)+1:ℝ)*2^k := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp
        (Nat.lt_succ_self (X/2^k))
    rw [le_div_iff₀ (size_pos ..),size] at hl
    apply (mul_lt_mul_iff_left₀ (show 0 < (2:ℝ)^k by positivity)).mp
    linarith
  rw [div_le_iff₀ (by positivity)] at hs
  linarith


/-- Every finite binary pattern has positive lower frequency, including
the exclusion of all intervening successes. The occurrences counted here
have disjoint intervals. -/
theorem patterns (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) (hu : 0 < u)
    (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ X : ℕ, t ≤ (X:ℝ)/size m a k →
      (X:ℝ)/size m a k ≤ u → ∀ f : ℕ → Bool,
      c * scale m a k ≤ (occurrences m K a X k l f).card := by
  obtain ⟨T,hT,hl,hh⟩ := thresholds ha t u
  obtain ⟨δ,hδ,J,N,hd⟩ := DyadicPatterns.abundance l (beta_pos ha) (beta_lt ha).le hT
  let ε := t * δ / 8
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨j,hj,hj'⟩ := ((scaled_low m K ha ht u he).and (eventually_ge_atTop J)).exists
  have hg := mesh_agreement hm K ha (k := id) (u := fun k => 2^k)
    tendsto_id (fun _ => .of_forall fun _ => Nat.ModEq.refl _)
    (show 0 < 2*u by positivity) (show 0 < ε/(2:ℝ)^j by positivity) j
  obtain ⟨R,hR,hR₁,hR₂⟩ := (hg.and ((eventually_ge_atTop N).and (eventually_ge_atTop (l+2)))).exists
  let P := PrimeArcs.Pair.modulus R (PrimeArcs.odds (R+1))
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop j,hR,
    (scale_top m ha).eventually (eventually_ge_atTop ((l+P+1:ℝ)/(t/2)))]
    with k hk he' hs X h₁ h₂ f
  have hb := pattern_bound ha ht hu hl hh hk h₁ h₂ hR₂ f hδ (hd j hj' R hR₁ k f) K
  have hhi := hj k hk X h₁ h₂
  have hlow := (mul_le_mul_of_nonneg_right (enough_room h₁ l P ht hs) hδ.le).trans hb
  simp only [id_eq] at he'
  rw [show ε/(2:ℝ)^j * meshScale m a j k = ε * scale m a k by
    unfold meshScale
    field_simp] at he'
  have heq : (t/2 * scale m a k) * δ = 4 * (ε * scale m a k) := by unfold ε; ring
  linarith only [hlow,he',hhi,heq,mul_pos he (scale_pos m a k)]

end ArithmeticDerivative.Collision.Ordinary.Windows
