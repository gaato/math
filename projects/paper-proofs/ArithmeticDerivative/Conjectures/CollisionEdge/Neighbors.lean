module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Rough
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent inputs on the supporting line

Allocate logarithmic size to 4^k and 27^l. The remaining prime factors
escape to infinity. The Chinese remainder construction works even when
one of the two target rates is zero.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology NumberTheory.ConsecutivePowers

theorem slope_27 (j : ℕ) : slope rule (27^j) = j := by
  rw [ordinary_rule.slope_pow (by decide : 0 < 27)]
  have h : slope rule 27 = 1 := by
    rw [slope,rule,show D 27 = 27 by decide +kernel]; norm_num
  rw [h,mul_one]

theorem log_27 (j : ℕ) : log ↑(27^j : ℕ) = j * log 27 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]

private theorem assemble {t : ℕ → ℝ} {n k u : ℕ → ℕ} {α : ℝ} {p : ℕ}
    (hp : 0 < p) (hs : ∀ j : ℕ, slope rule (p^j) = j)
    (ht : ∀ i, 0 < t i) (hl : Tendsto (fun i => log (n i) / t i) atTop (𝓝 1))
    (hn : ∀ i, 0 < n i) (hk : Tendsto (fun i => (k i : ℝ) / t i) atTop (𝓝 α))
    (he : ∀ i, n i = p^(k i)*u i) (hr : ∀ i, Rough (i+2) (u i)) :
    Tendsto (fun i => rate rule (n i)) atTop (𝓝 α) := by
  have hu (i) : 0 < u i := Nat.pos_of_mul_pos_left (by rw [← he]; exact hn i :
    0 < p^(k i)*u i)
  have hv (i) : u i ≤ n i := by rw [he]; exact Nat.le_mul_of_pos_left _ (pow_pos hp _)
  have h := (hk.add (rough_slope ht hl hu hv hr)).div hl one_ne_zero
  rw [add_zero,div_one] at h
  refine h.congr fun i => ?_
  simp only [Pi.div_apply,← add_div,div_div_div_cancel_right₀ (ht i).ne']
  change _ = slope rule (n i) / log (n i)
  rw [he,ordinary_rule.slope_mul (pow_pos hp _) (hu i),hs]

/-- Adjacent rate pairs on log(4) α + log(27) β = 1 are realized
without any external height hypothesis. -/
theorem neighbors_on_line {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hs : log 4 * α + log 27 * β = 1) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun i => rate rule (n i)) atTop (𝓝 α) ∧
      Tendsto (fun i => rate rule (n i+1)) atTop (𝓝 β) := by
  choose C hc h using fun i : ℕ => neighbors (i+2)
  obtain ⟨t,ht,ht',hC⟩ := choose_scale C
  let k (i : ℕ) := ⌊α*t i⌋₊ + 1
  let l (i : ℕ) := ⌊β*t i⌋₊ + 1
  have hk : Tendsto (fun i => (k i : ℝ)/t i) atTop (𝓝 α) := succ_floor_ratio ht' ha
  have hl : Tendsto (fun i => (l i : ℝ)/t i) atTop (𝓝 β) := succ_floor_ratio ht' hb
  let Q (i : ℕ) := 4^(k i) * 27^(l i)
  have hq (i) : 0 < Q i := by unfold Q; positivity
  have crt (i : ℕ) : ∃ n u v : ℕ, Q i ≤ n ∧ n+1 ≤ C i*Q i ∧
      n = 4^(k i)*u ∧ n+1 = 27^(l i)*v ∧ Rough (i+2) u ∧ Rough (i+2) v := by
    have h' := h i (2*k i) (3*l i) (by unfold k; positivity) (by unfold l; positivity)
    simp only [Q,pow_mul,show (2:ℕ)^2 = 4 by decide,show (3:ℕ)^3 = 27 by decide] at h' ⊢
    exact h'
  choose n u v hn hu he he' hr hr' using crt
  have hn₀ (i) : 0 < n i := (hq i).trans_le (hn i)
  have hlow : Tendsto (fun i => log (Q i) / t i) atTop (𝓝 1) := by
    have hh := (hk.const_mul (log 4)).add (hl.const_mul (log 27))
    rw [hs] at hh
    refine hh.congr fun i => ?_
    unfold Q
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),log_four_pow,log_27]
    ring
  have hhigh : Tendsto (fun i => log ↑(C i*Q i : ℕ) / t i) atTop (𝓝 1) := by
    have hh := hC.add hlow
    rw [zero_add] at hh
    refine hh.congr fun i => ?_
    rw [Nat.cast_mul (C i) (Q i),log_mul (Nat.cast_ne_zero.mpr (hc i).ne')
      (Nat.cast_ne_zero.mpr (hq i).ne'),add_div]
  have sandwich (a : ℕ → ℕ) (h₁ : ∀ i, Q i ≤ a i) (h₂ : ∀ i, a i ≤ C i*Q i) :
      Tendsto (fun i => log (a i) / t i) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun i => div_le_div_of_nonneg_right
        (log_le_log (Nat.cast_pos.mpr (hq i)) (Nat.cast_le.mpr (h₁ i))) (ht i).le)
      (fun i => div_le_div_of_nonneg_right (log_le_log
        (Nat.cast_pos.mpr ((hq i).trans_le (h₁ i))) (Nat.cast_le.mpr (h₂ i))) (ht i).le)
  have ht₁ := sandwich n hn (fun i => (Nat.le_succ _).trans (hu i))
  have ht₂ := sandwich (fun i => n i+1) (fun i => (hn i).trans (Nat.le_succ _)) hu
  refine ⟨n,?_,assemble (by decide : 0 < 4) slope_four ht ht₁ hn₀ hk he hr,
    assemble (by decide : 0 < 27) slope_27 ht ht₂ (fun i => Nat.succ_pos _) hl he' hr'⟩
  have hg : Tendsto (fun i => log (n i)) atTop atTop :=
    (ht₁.pos_mul_atTop zero_lt_one ht').congr (fun i => div_mul_cancel₀ _ (ht i).ne')
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact (tendsto_exp_atTop.comp hg).congr (fun i => exp_log (Nat.cast_pos.mpr (hn₀ i)))

end ArithmeticDerivative.Collision.Ordinary.Edge
