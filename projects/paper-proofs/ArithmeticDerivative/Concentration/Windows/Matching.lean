module

public import ArithmeticDerivative.Concentration.Windows.Weights
import NumberTheory.Distribution.Density
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agreement with the table on the whole dyadic grid

First choose how many two-adic layers to keep. For each retained layer
one can use the odd cofactor estimate with its own rescaled window.
The deeper layers cost at most one error per multiple of a large power
of two.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {a t ε : ℝ} {m : ℕ} {k : ℕ → ℕ} {u : ℕ → ℕ}

private theorem peel {x η : ℝ} (hx : 0 ≤ x) (b : ℕ) {f : ℕ → ℝ} (hf : ∀ v, f v ≤ 1)
    (h : ∀ j ∈ range b, (∑ v ∈ Ioc 0 ⌊x / (2:ℝ)^j⌋₊ with ¬2 ∣ v, f (2^j*v)) ≤ η) :
    (∑ v ∈ Ioc 0 ⌊x⌋₊, f v) ≤ b*η + x/2^b := by
  induction b generalizing x f with
  | zero =>
    apply (sum_le_card_nsmul _ _ 1 (fun i _ => hf i)).trans
    simpa using Nat.floor_le hx
  | succ b ih =>
    have he : ∀ j ∈ range b,
        (∑ v ∈ Ioc 0 ⌊x / 2 / (2:ℝ)^j⌋₊ with ¬2 ∣ v, f (2^j*v*2)) ≤ η := by
      intro j hj
      have h' := h (j+1) (by simpa using hj)
      rw [show x/2/(2:ℝ)^j = x/2^(j+1) by rw [pow_succ]; field_simp]
      simpa only [show ∀ v : ℕ, 2^(j+1)*v = 2^j*v*2 from
        fun v => by rw [pow_succ]; ring] using h'
    have hh := ih (show 0 ≤ x/2 by positivity) (f := fun i => f (i*2)) (fun i => hf _) he
    have ho := h 0 (by simp)
    simp only [pow_zero,div_one,one_mul] at ho
    rw [← sum_filter_add_sum_filter_not _ (fun v => 2 ∣ v),
      sum_multiples (by decide : 0 < 2),Nat.floor_div_natCast,Nat.floor_natCast,
      ← Nat.floor_div_natCast,Nat.cast_ofNat]
    apply (add_le_add hh ho).trans
    rw [Nat.cast_succ,pow_succ]
    exact le_of_eq (by field_simp; ring)

/-- Mesh normalization for the grid of step 2^(k-j). -/
def meshScale (m : ℕ) (a : ℝ) (j k : ℕ) := (2:ℝ)^j * scale m a k

theorem meshScale_pos (m : ℕ) (a : ℝ) (j k : ℕ) : 0 < meshScale m a j k :=
  mul_pos (by positivity) (scale_pos ..)

theorem meshScale_top (m : ℕ) (ha : topRate < a) (j : ℕ) :
    Tendsto (meshScale m a j) atTop atTop :=
  (scale_top m ha).const_mul_atTop (by positivity)

def mismatch (m K : ℕ) (a : ℝ) (R j k : ℕ) (u : ℕ) (i : ℕ) :=
  |bit (success m K a (2^(k-j)*i)) - bit ((i:ℝ) ≤ weight a R j u i * meshScale m a j k)|

theorem mismatch_le (m K : ℕ) (a : ℝ) (R j k : ℕ) (u : ℕ) (i : ℕ) :
    mismatch m K a R j k u i ≤ 1 := by
  unfold mismatch
  exact abs_sub_le_iff.mpr
    ⟨sub_le_self _ (bit_nonneg _) |>.trans (bit_le _),sub_le_self _ (bit_nonneg _) |>.trans (bit_le _)⟩

private theorem odd_mesh (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hmod : ∀ R, ∀ᶠ n in atTop,
      2^k n ≡ u n [MOD period R]) (ht : 0 < t) (he : 0 < ε) (j h : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n in atTop, (∑ v ∈ Ioc 0 ⌊t*meshScale m a j (k n) / 2^h⌋₊
      with ¬2 ∣ v, mismatch m K a R j (k n) (u n) (2^h*v)) ≤ ε*meshScale m a j (k n) := by
  let d := base a ^ j / base a ^ h
  have hd := div_pos (pow_pos (base_pos a) j) (pow_pos (base_pos a) h)
  have h' : Tendsto (fun n => k n-j+h) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (k n-j) h) ((tendsto_sub_atTop_nat j).comp hk)
  filter_upwards [eventually_ge_atTop h,odd_agreement hm K ha
    (mul_pos ht hd) (mul_pos (mul_pos he (show 0 < (2:ℝ)^h by positivity)) hd)] with R hR hr
  filter_upwards [hk.eventually (eventually_ge_atTop j),hmod R,h'.eventually hr] with n hn hm' hx
  have hs : meshScale m a j (k n) = 2^h * (d * scale m a (k n-j+h)) :=
    (layer_rescale m a hn h).symm
  rw [hs, show t*(2^h * (d * scale m a (k n-j+h))) / 2^h = t*d*scale m a (k n-j+h) by
    field_simp]
  apply le_trans _ (hx.trans_eq (by unfold d; ring))
  apply le_of_eq
  apply sum_congr rfl
  intro v hv
  have hw := layer_weight ha hn hm' (mem_filter.mp hv).2 (show h ≤ R+j by omega)
  have hc : (↑(2^h*v:ℕ):ℝ) ≤ weight a R j (u n) (2^h*v) * meshScale m a j (k n) ↔
      (v:ℝ) ≤ exp (residueScore a R (2^(k n-j+h)*v % period R)) * scale m a (k n-j+h) := by
    rw [hs,← hw,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show weight a R j (u n) (2^h*v) * (2^h * (d * scale m a (k n-j+h))) =
        2^h * (weight a R j (u n) (2^h*v) * d * scale m a (k n-j+h)) by ring]
    exact mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^h)
  rw [mismatch,hc,← mul_assoc,← pow_add]


/-- The actual grid and the explicit residue table disagree on a
vanishing fraction of entries as both cutoffs grow, in this order. -/
theorem mesh_agreement (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hmod : ∀ R, ∀ᶠ n in atTop,
      2^k n ≡ u n [MOD period R]) (ht : 0 < t) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ n in atTop, (∑ v ∈ Ioc 0 ⌊t*meshScale m a j (k n)⌋₊,
      mismatch m K a R j (k n) (u n) v) ≤ ε*meshScale m a j (k n) := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (t/(ε/2)) (by norm_num : (1:ℝ)<2)
  let η := ε/2/(b+1:ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hb' : b*η ≤ ε/2 := by
    rw [show ε/2 = (b+1:ℝ)*η by unfold η; field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le
  have ht' : t/2^b ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hb).le)
  have H := (eventually_all_finset (range b)).mpr fun h _ =>
    odd_mesh hm K ha hk hmod ht hη j h
  filter_upwards [H] with R hR
  filter_upwards [(eventually_all_finset _).mpr hR] with n hn
  have hp := meshScale_pos m a j (k n)
  refine (peel (mul_pos ht hp).le b (mismatch_le m K a R j (k n) (u n)) hn).trans ?_
  convert mul_le_mul_of_nonneg_right (add_le_add hb' ht') hp.le using 1 <;> ring

end ArithmeticDerivative.Collision.Ordinary.Phase
