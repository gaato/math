module

public import ArithmeticDerivative.Concentration.Windows.Agreement
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A periodic cutoff table for a dyadic grid

At a fixed depth the untested points are divisible by a high power
of two. Their number is negligible even before testing for success.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {a t ε : ℝ} {m : ℕ} {k : ℕ → ℕ}

private theorem tables (hm : 0 < m) (K : ℕ) (ha : topRate < a) (l : ℕ)
    (hk : Tendsto k atTop atTop) (h : StablePowers k) (ht : 0 < t) (he : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ ∃ w : ℕ → ℝ, (∀ r, 0 ≤ w r) ∧
      (∀ i j, i ≡ j [MOD b] → w i = w j) ∧
      ∀ᶠ n in atTop, (∑ u ∈ Ioc 0 (cut m a (k n) t),
        |bit (success m K a (2^(k n)*u)) - bit ((u:ℝ) ≤ w u * scale m a (k n))|) ≤
        (ε+t/2^l) * scale m a (k n) := by
  induction l generalizing k t ε with
  | zero =>
    refine ⟨1,one_pos,fun _ => 0,fun _ => le_rfl,fun _ _ _ => rfl,.of_forall fun n => ?_⟩
    have hs := scale_pos m a (k n)
    apply (sum_le_card_nsmul _ _ 1 ?_).trans
    · simp only [Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one,pow_zero,div_one]
      exact (Nat.floor_le (mul_pos ht hs).le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left he.le) hs.le)
    intro u hu
    have hp : (0:ℝ) < u := Nat.cast_pos.mpr (mem_Ioc.mp hu).1
    simp only [zero_mul,bit_no (not_le.mpr hp),sub_zero,abs_of_nonneg (bit_nonneg _)]
    exact bit_le _
  | succ l ih =>
    have hstep := step_pos a
    let t' := t / (2*step a)
    let ε' := ε / (2*step a)
    obtain ⟨b,hb,f,hf,hf',hf''⟩ := odd_table hm K ha hk h ht (half_pos he)
    obtain ⟨c,hc,g,hg,hg',hg''⟩ := ih (k := fun n => k n+1)
      (tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk) h.succ
      (show 0 < t' by unfold t'; positivity) (show 0 < ε' by unfold ε'; positivity)
    let w (u : ℕ) := if 2 ∣ u then 2*step a*g (u/2) else f u
    refine ⟨2*c*b,by positivity,w,fun u => ?_,fun i j hij => ?_,?_⟩
    · unfold w
      split
      · exact mul_nonneg (by positivity) (hg _)
      exact hf _
    · have h₂ := hij.of_dvd (dvd_mul_right (2*c) b)
      have hd := h₂.dvd_iff (dvd_mul_right 2 c)
      unfold w
      simp only [hd]
      split
      · rename_i h'
        have hi := hd.mpr h'
        have heq : i/2 ≡ j/2 [MOD c] := by
          apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
          rw [Nat.mul_div_cancel' hi,Nat.mul_div_cancel' h']
          exact h₂
        rw [hg' _ _ heq]
      exact hf' _ _ (hij.of_dvd (dvd_mul_left ..))
    filter_upwards [hf'',hg''] with n hn hn'
    let cost (u : ℕ) := |bit (success m K a (2^(k n)*u)) -
      bit ((u:ℝ) ≤ w u * scale m a (k n))|
    let S := Ioc 0 (cut m a (k n) t)
    have hodd : (∑ u ∈ S with ¬2 ∣ u, cost u) ≤ ε/2 * scale m a (k n) := by
      apply le_trans _ hn
      apply le_of_eq
      apply sum_congr rfl
      intro u hu
      simp only [cost,w,ite_eq_right (mem_filter.mp hu).2]
    have hcut : ⌊(↑(cut m a (k n) t):ℝ)/(2:ℕ)⌋₊ = cut m a (k n+1) t' := by
      rw [Nat.floor_div_natCast,Nat.floor_natCast,cut,cut,← Nat.floor_div_natCast,
        Nat.cast_ofNat,scale_succ]
      congr 1
      unfold t'
      field_simp
    have heven : (∑ u ∈ S with 2 ∣ u, cost u) ≤
        (ε'+t'/2^l) * scale m a (k n+1) := by
      unfold S
      rw [sum_multiples (by decide : 0 < 2),hcut]
      apply le_trans _ hn'
      apply le_of_eq
      apply sum_congr rfl
      intro u _
      have H : (↑(u*2):ℝ) ≤ w (u*2) * scale m a (k n) ↔
          (u:ℝ) ≤ g u * scale m a (k n+1) := by
        simp only [Nat.cast_mul,Nat.cast_ofNat,w,ite_eq_left (dvd_mul_left _ _),
          Nat.mul_div_cancel _ (by decide : 0 < 2),scale_succ]
        rw [show 2*step a*g u*scale m a (k n) =
          (g u*(step a*scale m a (k n)))*2 by ring]
        exact mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 2)
      unfold cost
      rw [H,pow_succ,mul_assoc (2^k n : ℕ),mul_comm 2 u]
    change (∑ u ∈ S, cost u) ≤ _
    rw [← sum_filter_add_sum_filter_not S (fun u => 2 ∣ u)]
    apply (add_le_add heven hodd).trans
    rw [scale_succ,pow_succ]
    unfold ε' t'
    exact le_of_eq (by field_simp; ring)

/-- Under stabilization modulo odd integers, the whole grid can be
approximated by one residue table per tolerance. -/
theorem grid_approximation (hm : 0 < m) (K : ℕ) (ha : topRate < a) (hk : Tendsto k atTop atTop)
    (h : StablePowers k) : Moving.Approximable (fun n => scale m a (k n))
      (fun n u => success m K a (2^(k n)*u)) := by
  intro t ht ε he
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (t/(ε/2)) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ (by positivity),mul_comm] at hl
  have hu := (div_lt_iff₀ (show (0:ℝ)<2^l by positivity)).mpr hl
  obtain ⟨b,hb,w,hw,hw',h'⟩ := tables hm K ha l hk h ht (half_pos he)
  exact ⟨b,hb,w,hw,hw',h'.mono fun n hn =>
    hn.trans (mul_le_mul_of_nonneg_right (by linarith) (scale_pos ..).le)⟩

end ArithmeticDerivative.Collision.Ordinary.Phase
