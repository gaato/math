module

public import NumberTheory.AdditiveFunctions.MeanDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local variation of a completely additive function

Compare two dilations of a logarithmically weighted sum in either order.
The weight of each integer block [tk,t(k+1)) agrees exactly with that
of [k,k+1). If all the ratios of neighbouring differences to log steps
agree on a tail, complete additivity forces a multiple of the logarithm.
Otherwise a single pair of ratios gives a linear lower bound at every scale.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.AdditiveFunctions

open Finset Real

variable {f : ℕ → ℝ} {m n k t a b : ℕ}

private def step (i : ℕ) := log (i+1 : ℕ) - log i

private def integralSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, step i * f i

private theorem step_pos (hk : 0 < k) : 0 < step k :=
  sub_pos.mpr (log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self k))

private theorem step_small (hk : 0 < k) : step k * k ≤ 1 := by
  have h : (0:ℝ) < k := by positivity
  unfold step
  rw [← log_div (by positivity) h.ne']
  have hl := log_le_sub_one_of_pos (div_pos (show (0:ℝ) < (k+1:ℕ) by positivity) h)
  refine (mul_le_mul_of_nonneg_right hl h.le).trans ?_
  rw [sub_mul,div_mul_cancel₀ _ h.ne',Nat.cast_add,Nat.cast_one]
  linarith

private theorem step_sum (ht : 0 < t) (hk : 0 < k) :
    ∑ i ∈ Ico (t*k) (t*(k+1)), step i = step k := by
  unfold step
  rw [sum_Ico_sub (fun i : ℕ => log i) (Nat.mul_le_mul_left t (Nat.le_succ k)),
    Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

private theorem weighted_block (f : ℕ → ℝ) (ht : 0 < t) (hk : 0 < k) :
    |integralSum f (t*(k+1)) - integralSum f (t*k) - step k * f (t*k)| * k ≤
      variation f (t*(k+1)) - variation f (t*k) := by
  let V := variation f (t*(k+1)) - variation f (t*k)
  have hmn := Nat.mul_le_mul_left t (Nat.le_succ k)
  have hv : 0 ≤ V := sub_nonneg.mpr (variation_mono f hmn)
  have h (i) (hi : i ∈ Ico (t*k) (t*(k+1))) : |step i * (f i - f (t*k))| ≤ step i * V := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hs := step_pos ((Nat.mul_pos ht hk).trans_le hl)
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le_variation f hl).trans
      (sub_le_sub (variation_mono f hu.le) le_rfl)) hs.le
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at he
  rw [step_sum ht hk,sum_Ico_eq_sub _ hmn] at he
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (step_small hk) hv).trans_eq (one_mul V)

private theorem weighted_range
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (ht : 0 < t) (hm : 0 < m) (hmn : m ≤ n) :
    |integralSum f (t*n) - integralSum f (t*m) - (integralSum f n - integralSum f m)
      - (log n - log m) * f t| * m ≤ variation f (t*n) - variation f (t*m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp := hm.trans_le hn
    have hb := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn)
      (abs_nonneg _)).trans (weighted_block f ht hp)
    rw [h t n ht hp] at hb
    have hs : integralSum f (n+1) = integralSum f n + (log (n+1:ℕ)-log n)*f n :=
      sum_range_succ _ _
    rw [hs]
    unfold step at hb
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul,abs_le] at hb ih ⊢
    constructor <;> linarith only [hb,ih]

private theorem rescale
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m) :
    |integralSum f (t*(b*m)) - integralSum f (t*(a*m)) -
        (integralSum f (b*m) - integralSum f (a*m)) - (log b - log a) * f t| * m ≤
      variation f (t*(b*m)) - variation f (t*(a*m)) := by
  have hb := ha.trans_le hab
  have he := weighted_range h ht (Nat.mul_pos ha hm) (Nat.mul_le_mul_right m hab)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),add_sub_add_right_eq_sub] at he
  rw [← Nat.cast_mul] at he
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left m ha))
    (abs_nonneg _)).trans he

private theorem dilations
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    |step a * (f (b+1) - f b) - step b * (f (a+1) - f a)| * m ≤
      4 * (variation f ((a+1)*((b+1)*m)) - variation f (a*(b*m))) := by
  have h₁ := rescale h ha hb (Nat.le_succ _) hm
  have h₂ := rescale h (Nat.succ_pos a) hb (Nat.le_succ _) hm
  have h₃ := rescale h hb ha (Nat.le_succ _) hm
  have h₄ := rescale h (Nat.succ_pos b) ha (Nat.le_succ _) hm
  rw [mul_left_comm b (a+1) m,mul_left_comm b a m] at h₃
  rw [mul_left_comm (b+1) (a+1) m,mul_left_comm (b+1) a m] at h₄
  have hv₁ := variation_mono f (Nat.mul_le_mul_left a (Nat.mul_le_mul_right m (Nat.le_succ b)))
  have hv₂ := variation_mono f (Nat.mul_le_mul_right ((b+1)*m) (Nat.le_succ a))
  have hv₃ := variation_mono f (Nat.mul_le_mul_left (a+1) (Nat.mul_le_mul_right m (Nat.le_succ b)))
  have hv₄ := variation_mono f (Nat.mul_le_mul_right (b*m) (Nat.le_succ a))
  unfold step
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul,abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hv₁,hv₂,hv₃,hv₄]

private theorem proportional
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hk : 0 < k) (hs : ∀ a, k ≤ a →
      step k * (f (a+1) - f a) = step a * (f (k+1) - f k)) :
    ∃ r : ℝ, ∀ a : ℕ, 0 < a → f a = r * log a := by
  let r := (f (k+1) - f k) / step k
  have he (n : ℕ) (hn : k ≤ n) : f n - f k = r * (log n - log k) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have he : f (n+1) - f n = r * (log (n+1:ℕ) - log n) := by
        apply mul_left_cancel₀ (step_pos hk).ne'
        rw [hs n hn,← mul_assoc,
          show step k * r = f (k+1) - f k from mul_div_cancel₀ _ (step_pos hk).ne']
        exact mul_comm _ _
      linarith only [ih,he]
  refine ⟨r, fun a ha => ?_⟩
  have he' := he (a*k) (Nat.le_mul_of_pos_left _ ha)
  rw [h a k ha hk,add_sub_cancel_right,Nat.cast_mul,log_mul (by positivity) (by positivity),
    add_sub_cancel_right] at he'
  exact he'

/-- A single pair of nearby rational dilations gives a linear lower bound
on total variation. The relative length can be made smaller than 1/S. -/
theorem local_variation
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hn : ¬ ∃ r : ℝ, ∀ x : ℕ, 0 < x → f x = r * log x) (S : ℕ) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ S * (B-A) < A ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 0 < m →
        δ * m ≤ variation f (B*m) - variation f (A*m) := by
  let a := 3*S+1
  have ha : 0 < a := by omega
  have he := mt (proportional h ha) hn
  push Not at he
  obtain ⟨b,hab,hb'⟩ := he
  have hb := ha.trans_le hab
  let D := step a * (f (b+1) - f b) - step b * (f (a+1) - f a)
  have hp : 0 < |D| := abs_pos.mpr (sub_ne_zero.mpr hb')
  refine ⟨a*b, (a+1)*(b+1), by positivity, by nlinarith, ?_, |D|/4, by positivity, ?_⟩
  · rw [show (a+1)*(b+1)-a*b = a+b+1 by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring]
    have hu : S*(a+b+1) ≤ S*(3*b) := Nat.mul_le_mul_left S (by omega)
    exact hu.trans_lt (by unfold a; nlinarith)
  intro m hm
  have hv := dilations h ha hb hm
  rw [← mul_assoc (a+1),← mul_assoc a b] at hv
  unfold D
  linarith only [hv]

/-- The completely additive case of Wirsing's local criterion, in
contrapositive form. Every sufficiently large dyadic interval has
variation at least a fixed positive multiple of its length. -/
theorem dyadic_variation_lower
    (h : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hn : ¬ ∃ r : ℝ, ∀ x : ℕ, 0 < x → f x = r * log x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * X ≤ variation f (2*X) - variation f X := by
  obtain ⟨A,B,hA,hB,hw,δ,hδ,hv⟩ := local_variation h hn 1
  refine ⟨δ / A,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (A*B)] with X hX
  let m := X/A+1
  have hm : X < A*m := Nat.lt_mul_div_succ X hA
  have hu : A*m ≤ X + A := by
    unfold m
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le X A) _
  have hw' : B+1 ≤ 2*A := by omega
  have hh : B*m ≤ 2*X := by
    apply Nat.le_of_mul_le_mul_left _ hA
    calc
      A*(B*m) = B*(A*m) := by ring
      _ ≤ B*(X+A) := Nat.mul_le_mul_left _ hu
      _ ≤ A*(2*X) := by nlinarith only [hX,Nat.mul_le_mul_right X hw']
  refine le_trans ?_ ((hv m (Nat.succ_pos _)).trans (sub_le_sub
    (variation_mono f hh) (variation_mono f hm.le)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < A),mul_assoc,mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm.le) hδ.le

end NumberTheory.AdditiveFunctions
