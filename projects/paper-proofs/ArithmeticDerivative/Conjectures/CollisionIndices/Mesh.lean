module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Minimum
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the logarithm of the gap at a prescribed slope

A prime self-power p^p contributes one unit of slope. Starting with
d copies of 4, replacing one copy adds p log p - log 4 to the log gap.
Bertrand's postulate lets the ranges for consecutive d overlap.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology

theorem slope_self {m : ℕ} (hm : 0 < m) : slope rule (m^m) = D m := by
  rw [ordinary_rule.slope_pow hm, slope, Int.cast_natCast, mul_div_cancel₀ _ (by positivity)]

theorem log_four_pos : 0 < log 4 := log_pos (by norm_num)

/-- An increment spanning the difference between consecutive squares
while leaving no hole above the previous range. -/
private theorem step_prime :
    ∀ᶠ j : ℕ in atTop, ∃ p : ℕ, p.Prime ∧
      2*(j:ℝ)+1 ≤ p * log p - log 4 ∧ p * log p - log 4 ≤ (j:ℝ)^2 := by
  have hl : Tendsto (fun j : ℕ => log j) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun j : ℕ => log (2*j) / (j:ℝ)) atTop (𝓝 0) := by
    have ht' := ((tendsto_const_nhds (x := log 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add log_over_index
    rw [add_zero] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_mul (by norm_num) (by positivity), add_div]
  filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_ge_atTop 3),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1+log 4))]
    with j hj hlog hsmall hj'
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul j hj.ne'
  have hjp : (j:ℝ) ≤ p := by exact_mod_cast h₁.le
  have hpj : (p:ℝ) ≤ 2*j := by exact_mod_cast h₂
  have h3 : 3 ≤ log p := hlog.trans (log_le_log (by positivity) hjp)
  have h₄ := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p) hpj
  rw [div_lt_iff₀ (by positivity)] at hsmall
  refine ⟨p,hp,?_,?_⟩
  · linarith only [hj',hjp,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) p)]
  · have hb := mul_le_mul hpj (h₄.trans hsmall.le) (by linarith) (by positivity)
    linarith only [hb,log_four_pos]

/-- Every log gap up to d² above the minimum can be approximated from
below with an absolute error independent of d. -/
theorem log_mesh :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ≤ (d:ℝ)^2 →
      ∃ c : ℕ, 0 < c ∧ slope rule c = d ∧
        log c ≤ d * log 4 + x ∧ d * log 4 + x ≤ log c + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp step_prime
  refine ⟨(N:ℝ)^2, by positivity, ?_⟩
  intro d
  induction d with
  | zero =>
    intro x hx hu
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)] at hu
    rw [le_antisymm hu hx]
    exact ⟨1,one_pos,by simp [slope,rule],by simp,by simp⟩
  | succ j ih =>
    intro x hx hu
    by_cases h : x ≤ (j:ℝ)^2
    · obtain ⟨c,hc,hs,hl,hr⟩ := ih x hx h
      refine ⟨c*4, by positivity, ?_, ?_, ?_⟩
      · rw [ordinary_rule.slope_mul hc (by decide),hs,Nat.cast_succ]
        exact congrArg _ (by simpa using slope_four 1 : slope rule 4 = 1)
      all_goals
        rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by norm_num), Nat.cast_succ]
        linarith
    rcases le_or_gt N j with hj|hj
    · obtain ⟨p,hp,hl,hr⟩ := hN j hj
      let y := x - (p * log p - log 4)
      rw [Nat.cast_succ] at hu
      obtain ⟨c,hc,hs,hl',hr'⟩ := ih y (by unfold y; linarith) (by unfold y; linarith)
      have hp' := hp.pos
      refine ⟨c*p^p, by positivity, ?_, ?_, ?_⟩
      · rw [ordinary_rule.slope_mul hc (by positivity),hs,slope_self hp',D_prime hp]
        simp
      all_goals
        rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,
          Nat.cast_succ]
        unfold y at hl' hr'
        linarith
    refine ⟨4^(j+1),by positivity,slope_four _,?_,?_⟩
    · rw [log_four_pow]; exact le_add_of_nonneg_right hx
    rw [log_four_pow]
    exact add_le_add_right (hu.trans (by gcongr; exact hj)) _

/-- Requiring m to divide the gap costs a bounded addition to its
logarithm. Any target from d log 4 up to d²/4 can be rounded upwards. -/
theorem multiple_mesh {m : ℕ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, ∀ y : ℝ, d * log 4 ≤ y → y ≤ (d:ℝ)^2/4 →
      ∃ c : ℕ, 0 < c ∧ m ∣ c ∧ slope rule c = d ∧ y ≤ log c ∧ log c ≤ y+B := by
  obtain ⟨C,hC,h⟩ := log_mesh
  let w := m^m
  have hw : 0 < w := by unfold w; positivity
  have hs : slope rule w = D m := slope_self hm
  have hl : D m * log 4 ≤ log w := by
    apply (mul_le_mul_iff_right₀ topRate_pos).mp
    rw [mul_left_comm,topRate_log,mul_one,← hs]
    exact slope_le_log hw
  refine ⟨log w - D m * log 4 + C, add_nonneg (sub_nonneg.mpr hl) hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2*D m),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C / log 4))]
    with d hd hd' y hy hu
  have hC' : C ≤ d * log 4 := (div_le_iff₀ log_four_pos).mp hd'
  let j := d - D m
  have hj : (j:ℝ) + D m = d := by exact_mod_cast (show j+D m = d by unfold j; omega)
  have hj' : (d:ℝ)/2 ≤ j := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show d ≤ j*2 by unfold j; omega)
  let x := y - d * log 4 + C
  have hx : x ≤ (j:ℝ)^2 := calc
    _ ≤ ((d:ℝ)/2)^2 := by unfold x; linarith
    _ ≤ _ := by gcongr
  obtain ⟨a,ha,hsa,h₁,h₂⟩ := h j x (by unfold x; linarith) hx
  refine ⟨a*w, by positivity, dvd_mul_of_dvd_right (dvd_pow_self m hm.ne') a, ?_, ?_, ?_⟩
  · rw [ordinary_rule.slope_mul ha hw,hsa,hs,hj]
  all_goals
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    unfold x at h₁ h₂
    linarith only [h₁,h₂,hl,congrArg (fun z => z*log 4) hj]

end ArithmeticDerivative.Collision.Ordinary
