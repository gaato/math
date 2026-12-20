module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Mesh
import ArithmeticDerivative.IntegralSlope
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving to a larger gap of the same slope

Replace the smallest prime self-power in a gap. If that prime is two
the increment in log size is exactly log(27/4). Otherwise Bertrand's
postulate controls the relative increment and the gap is already large.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real

variable {c d p : ℕ}

theorem log_three_cube : 3 * log 3 = log 27 := by
  rw [show (27:ℝ) = 3^3 by norm_num,log_pow,Nat.cast_ofNat]

theorem log27_bound : 7 * log 4 ≤ 3 * log 27 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 4^7) (by norm_num : (4:ℝ)^7 ≤ 27^3)
  rw [log_pow, log_pow] at h
  exact_mod_cast h

theorem atom_bound (hp : 3 ≤ p) : log 27 ≤ p * log p := by
  rw [← log_three_cube]
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact mul_le_mul h (log_le_log (by norm_num) h) (log_nonneg (by norm_num)) (by positivity)

theorem integral_iff (hc : 0 < c) :
    slope rule c = (d:ℝ) ↔ D c = c*d := by
  rw [slope,div_eq_iff (by positivity),mul_comm]
  unfold rule
  exact_mod_cast Iff.rfl

private theorem remove_atom (hc : 0 < c) (hs : slope rule c = (d:ℝ))
    (hp : p.Prime) (hd : p ∣ c) :
    ∃ a : ℕ, 0 < a ∧ c = a*p^p ∧ slope rule a + 1 = d := by
  have h := (integral_iff hc).mp hs
  obtain ⟨a,ha⟩ := IntegralSlope.self_power hp hd (by rw [h]; exact dvd_mul_right ..)
  rw [mul_comm] at ha
  have hp' := hp.pos
  rw [ha] at hs hc
  have ha' := Nat.pos_of_mul_pos_right hc
  rw [ordinary_rule.slope_mul ha' (by positivity),slope_self hp',D_prime hp,Nat.cast_one] at hs
  exact ⟨a,ha',ha,hs⟩

/-- Every gap beyond the minimum is at least 27/4 times the minimum. -/
theorem first_jump (hc : 0 < c) (hs : slope rule c = (d:ℝ)) :
    log c = d * log 4 ∨ d * log 4 + (log 27 - log 4) ≤ log c := by
  induction d generalizing c with
  | zero =>
    have h := (integral_iff hc).mp hs
    rw [mul_zero,D_eq_zero_iff] at h
    simp [show c = 1 by omega]
  | succ d ih =>
    by_cases h : 2 ∣ c
    · obtain ⟨a,ha,he,hs'⟩ := remove_atom hc hs Nat.prime_two h
      rw [Nat.cast_succ] at hs'
      rw [he, show (2:ℕ)^2 = 4 by decide,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity)
        (by norm_num),Nat.cast_succ]
      rcases ih ha (add_right_cancel hs') with hl|hl
      · left; linarith
      right; linarith
    have ho := odd_slope ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) c h
    change 3 * log 3 * slope rule c ≤ _ at ho
    rw [log_three_cube,hs,Nat.cast_succ] at ho
    rw [Nat.cast_succ]
    right
    linarith only [ho,mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 4)
      (by norm_num : (4:ℝ) ≤ 27)) (Nat.cast_nonneg (α := ℝ) d)]

private theorem atom_step (hp : 3 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p * log p < q * log q ∧
      7 * (q * log q - p * log p) ≤ 16 * (p * log p) := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hpos := log_pos (show (1:ℝ) < p by linarith)
  have hlt : (p:ℝ) < q := by exact_mod_cast hl
  have hle : (q:ℝ) ≤ 2*p := by exact_mod_cast hu
  have hlog := log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q) hle
  have hu' := mul_le_mul hle hlog (log_nonneg (by linarith)) (by positivity)
  rw [log_mul (by norm_num) (by positivity)] at hu'
  have hh := log27_bound
  rw [← log_three_cube,show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hh
  have hh' : 14 * log 2 ≤ 9 * log p := by
    linarith only [hh,log_le_log (by norm_num) hp']
  refine ⟨q,hq,mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hlt
    (log_le_log (by positivity) hlt.le) hpos (by positivity),?_⟩
  linarith only [hu',mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) p)]

/-- Two bounds for the increase in log size. The second applies when
all prime factors are odd and the initial log gap is at least d log 27. -/
theorem next_gap (hc : 0 < c) (hd : 0 < d) (hs : slope rule c = (d:ℝ)) :
    ∃ a : ℕ, c < a ∧ slope rule a = d ∧
      (log a = log c + (log 27 - log 4) ∨
        (d * log 27 ≤ log c ∧ 7 * d * (log a - log c) ≤ 16 * log c)) := by
  have hne : c ≠ 1 := by
    rintro rfl
    simp [slope,rule] at hs
    exact (show (0:ℝ) < d by positivity).ne hs
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  obtain ⟨a,ha,he,hs'⟩ := remove_atom hc hs hp (Nat.minFac_dvd _)
  have hpos := hp.pos
  have he' : log c = log a + p * log p := by
    rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow]
  have step (q : ℕ) (hq : q.Prime) (hb : p * log p < q * log q) :
      c < a*q^q ∧ slope rule (a*q^q) = d ∧ log ↑(a*q^q) = log a + q*log q := by
    have := hq.pos
    have heq : log ↑(a*q^q) = log a + q*log q := by
      rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow]
    refine ⟨?_,?_,heq⟩
    · exact_mod_cast (log_lt_log_iff (by positivity : (0:ℝ) < c)
        (by positivity : (0:ℝ) < ↑(a*q^q))).mp (by rw [he',heq]; exact add_lt_add_right hb _)
    rwa [ordinary_rule.slope_mul ha (by positivity),slope_self this,D_prime hq,Nat.cast_one]
  rcases eq_or_lt_of_le hp.two_le with hl|hl
  · have h2 : p*log p = log 4 := by
      rw [← hl,Nat.cast_ofNat,show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    have h3 : (3:ℕ) * log ↑(3:ℕ) = log 27 := by simpa using log_three_cube
    obtain ⟨h₁,h₂,h₃⟩ := step 3 Nat.prime_three
      (by rw [h2,h3]; exact log_lt_log (by norm_num) (by norm_num))
    exact ⟨_,h₁,h₂,Or.inl (by linarith only [h₃,h2,h3,he'])⟩
  obtain ⟨q,hq,hb,hΔ⟩ := atom_step hl
  obtain ⟨h₁,h₂,h₃⟩ := step q hq hb
  have hmin : p * log p * slope rule c ≤ log c :=
    slope_bound ordinary_rule (fun j hj => by rw [D_prime hj]; rfl) hp.one_lt c
      (fun _ hj h => Nat.minFac_le_of_dvd hj.two_le h)
  rw [hs] at hmin
  refine ⟨_,h₁,h₂,Or.inr ⟨?_,?_⟩⟩
  · linarith only [hmin,mul_le_mul_of_nonneg_left (atom_bound hl) (Nat.cast_nonneg (α := ℝ) d)]
  rw [h₃,he']
  linarith only [mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α := ℝ) d),
    hmin,he']

end ArithmeticDerivative.Collision.Ordinary
