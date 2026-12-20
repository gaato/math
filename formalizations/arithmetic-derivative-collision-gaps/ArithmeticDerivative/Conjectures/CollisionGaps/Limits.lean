module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Height
public import ArithmeticDerivative.Conjectures.CollisionGaps.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forced common divisors at high rates

We use log b to normalize the gcd and the gap, where a < b.
The bounds require neither a prescribed ratio nor the existence of
a limit for the gap exponent. For b/a tending to one, normalizing
by log a gives the same limits.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision

open Real Filter Topology

namespace Ordinary

/-- The bound for coprime inputs and, more generally, a subpower gcd. -/
def coprimeBound : ℝ := 1 / log 108

/-- The line joining the coprime bound to the rate at two. -/
def rateBound (θ : ℝ) : ℝ := coprimeBound + (topRate - coprimeBound) * θ

theorem coprimeBound_lt : coprimeBound < topRate := by
  have h₂ := zero_lt_one.trans_le one_le_two_log_two
  have h₃ := log_pos (by norm_num : (1:ℝ) < 3)
  exact one_div_lt_one_div_of_lt h₂ (by rw [log108]; linarith)

theorem rateBound_strictMono : StrictMono rateBound :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr coprimeBound_lt)) _

@[simp] theorem rateBound_zero : rateBound 0 = coprimeBound := by simp [rateBound]
@[simp] theorem rateBound_one : rateBound 1 = topRate := by simp [rateBound]

theorem rateBound_mul (θ : ℝ) :
    log 108 * rateBound θ = 1 + 3 * log 3 * topRate * θ := by
  have h₁ : log 108 * coprimeBound = 1 :=
    mul_one_div_cancel (log_pos (by norm_num : (1:ℝ) < 108)).ne'
  have h₂ : log 108 * topRate = 1 + 3 * log 3 * topRate := by
    rw [log108, add_mul, topRate, mul_one_div_cancel (zero_lt_one.trans_le one_le_two_log_two).ne']
  rw [rateBound, mul_add, ← mul_assoc, mul_sub, h₁, h₂]
  ring

variable {a b : ℕ → ℕ} {r θ : ℝ}

/-- Every exponent strictly below the inverse bound eventually works
as a lower bound on the gcd. The index filter can omit finitely many pairs. -/
theorem eventual_gcd_exponent (hp : ∀ᶠ i in atTop, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop) (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 r))
    (hθ : rateBound θ < r) : ∀ᶠ i in atTop, θ < gcdExponent (a i) (b i) := by
  have h₀ := log_pos (by norm_num : (1:ℝ) < 108)
  have h : 0 < log 108 * r - log 108 * rateBound θ :=
    sub_pos.mpr (mul_lt_mul_of_pos_left hθ h₀)
  obtain ⟨k, hk⟩ := exists_nat_gt (25 / (log 108 * r - log 108 * rateBound θ))
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have he : log 108 * rateBound θ + 25 / k < log 108 * r := by
    have hx := (div_lt_iff₀ h).mp hk
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hk']
    rwa [mul_comm _ (k : ℝ)]
  have ht := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb)
  have hlim : Tendsto (fun i => log 108 * rate rule (b i) - 13 * k / log (b i))
      atTop (𝓝 (log 108 * r)) := by
    simpa only [Function.comp_def, sub_zero] using
      (hr.const_mul (log 108)).sub (ht.const_div_atTop (13 * k))
  filter_upwards [hp, hlim.eventually_const_lt he] with i hi hbig
  obtain ⟨ha,hab,hd⟩ := hi
  have hy := rate_gap_bound ha hab hd le_rfl (Nat.cast_pos.mp hk')
  by_contra! hle
  have hz := mul_le_mul_of_nonneg_left (rateBound_strictMono.monotone hle) h₀.le
  rw [rateBound_mul, gcdExponent] at hz
  linarith only [hy, hz, hbig]

private theorem bound_of_lower {u : ℕ → ℝ} (hl : Tendsto u atTop (𝓝 θ))
    (he : ∀ t, rateBound t < r → ∀ᶠ i in atTop, t < u i) : r ≤ rateBound θ := by
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := exists_between h
  let t := (s - coprimeBound) / (topRate - coprimeBound)
  have ht : rateBound t = s := by
    unfold rateBound t
    rw [ mul_div_cancel₀ _ (sub_pos.mpr coprimeBound_lt).ne']
    ring
  have hle := ge_of_tendsto hl ((he t (ht.trans_lt hs')).mono fun _ h' => h'.le)
  exact hs.not_ge (ht ▸ rateBound_strictMono.monotone hle)

theorem rate_le_of_gcd_exponent
    (hp : ∀ᶠ i in atTop, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop) (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 r))
    (ht : Tendsto (fun i => gcdExponent (a i) (b i)) atTop (𝓝 θ)) : r ≤ rateBound θ :=
  bound_of_lower ht (fun _ => eventual_gcd_exponent hp hb hr)

theorem rate_le_of_gap_exponent
    (hp : ∀ᶠ i in atTop, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop) (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 r))
    (ht : Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 θ)) : r ≤ rateBound θ := by
  apply bound_of_lower ht
  intro t h
  filter_upwards [hp, eventual_gcd_exponent hp hb hr h] with i hi ht'
  exact ht'.trans_le (gcdExponent_le_gapExponent hi.2.1)

/-- At the top rate the gcd and the gap have full logarithmic size,
regardless of how the collisions were obtained. -/
theorem forced_at_top (hp : ∀ᶠ i in atTop, 1 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop) (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 topRate)) :
    Tendsto (fun i => gcdExponent (a i) (b i)) atTop (𝓝 1) ∧
    Tendsto (fun i => gapExponent (a i) (b i)) atTop (𝓝 1) := by
  have hg : Tendsto (fun i => gcdExponent (a i) (b i)) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun t ht => eventual_gcd_exponent hp hb hr ?_, ?_⟩
    · exact (rateBound_strictMono ht).trans_eq rateBound_one
    · intro t ht
      filter_upwards [hp] with i hi
      exact ((gcdExponent_le_gapExponent hi.2.1).trans (gapExponent_le_one hi.2.1)).trans_lt ht
  exact ⟨hg, tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
    (hp.mono fun _ h => gcdExponent_le_gapExponent h.2.1)
    (hp.mono fun _ h => gapExponent_le_one h.2.1)⟩

end Ordinary

/-- Restrictions on the joint spectrum for the ordinary derivative. -/
theorem JointLimit.ordinary_bound {m : ℕ → ℕ} {r θ : ℝ} (h : JointLimit Ordinary.rule m r θ) :
    r ≤ Ordinary.rateBound θ := by
  obtain ⟨a,b,s,ht⟩ := h
  have hb := tendsto_atTop_mono (fun i => (s.1 i).2.1.le) s.2.1
  refine Ordinary.rate_le_of_gap_exponent ?_ hb s.2.2.2.2.2 ht
  refine Eventually.of_forall fun i => ?_
  obtain ⟨h₁,h₂,_,_,_,he⟩ := s.1 i
  exact ⟨h₁, h₂, by simpa [Ordinary.rule] using he⟩

end ArithmeticDerivative.Collision
