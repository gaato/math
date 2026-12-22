module

public import NumberTheory.Counting.RadicalValues.SharpPowerFibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing Gaussian factors by quarter turns

For n+i = w z^e put ψ = arg(n+i) and γ = arg z. Rotate z by a unit
and compensate in w so that ψ − eγ lies in [0,eπ/2). The resulting
real lift of arg w has just e possible quarter-turn bins. Within one
bin the residue of n modulo k fixes w and therefore fixes the lift.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset PowerNeighbours Zsqrtd
open scoped Classical Real ComplexConjugate
variable {a b e k : ℕ} {w u z v : GaussianInt}

private def angle (z : GaussianInt) := (z : ℂ).arg

private theorem point_angle (ha : 0 < a) :
    0 ≤ angle (point a) ∧ angle (point a) < π / 2 := by
  constructor
  · apply Complex.arg_nonneg_iff.mpr
    simp [point]
  · apply Complex.arg_lt_pi_div_two_iff.mpr
    left
    simpa [point] using ha

private def turn : GaussianInt := ⟨0,1⟩

private theorem turn_norm (j : ℕ) : (turn ^ j).norm = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,norm_mul,ih,one_mul]
    decide

private theorem turn_angle (hz : z ≠ 0) (j : ℕ) :
    (angle (turn^j*z) : Real.Angle) =
      ((angle z - 2 * π + j * (π/2) : ℝ) : Real.Angle) := by
  have hi : (turn : ℂ) = Complex.I := by
    apply Complex.ext <;> simp [turn]
  have hz' := GaussianInt.toComplex_eq_zero.not.mpr hz
  unfold angle
  rw [GaussianInt.toComplex_mul, map_pow, hi,
    Complex.arg_mul_coe_angle (pow_ne_zero _ Complex.I_ne_zero) hz',
    Complex.arg_pow_coe_angle,Complex.arg_I, Real.Angle.coe_add, Real.Angle.coe_sub,
    Real.Angle.coe_two_pi, sub_zero, ← nsmul_eq_mul, Real.Angle.coe_nsmul,add_comm]

private def liftPhase (e a : ℕ) (z : GaussianInt) := angle (point a) - e * angle z

private theorem normalized (ha : 0 < a) (he : 2 ≤ e) (h : point a = w*z^e) :
    ∃ w' z' : GaussianInt, point a = w'*z'^e ∧ w'.norm = w.norm ∧
      0 ≤ liftPhase e a z' ∧ liftPhase e a z' < e * (π/2) := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : e ≠ 0),mul_zero] at h
    simpa [point] using congrArg Zsqrtd.im h
  obtain ⟨hp,hq⟩ := point_angle ha
  let x := angle (point a) - (e:ℝ) * (angle z - 2*π)
  let d := (e:ℝ) * (π/2)
  have hd : 0 < d := by unfold d; positivity
  have hx : 0 ≤ x := by
    have hg : angle z ≤ π := Complex.arg_le_pi _
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg e) (by linarith [Real.pi_pos] : angle z - 2*π ≤ 0)).trans hp)
  let j := ⌊x/d⌋₊
  have h₁ : (j:ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
  have h₂ : x < ((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  let g := angle z - 2 * π + j * (π/2)
  have hg : 0 ≤ angle (point a) - e*g ∧ angle (point a) - e*g < d := by
    dsimp [g,d,x] at *
    constructor <;> linarith only [h₁,h₂]
  have eg : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  have hc : -π < g ∧ g ≤ π := by
    unfold d at hg
    constructor
    · by_contra! hneg
      nlinarith [mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α := ℝ) e),Real.pi_pos]
    · by_contra! hpos
      nlinarith [mul_le_mul_of_nonneg_left hpos.le (Nat.cast_nonneg (α := ℝ) e),Real.pi_pos]
  have heq : angle (turn^j*z) = g := by
    have h' := congrArg Real.Angle.toReal (turn_angle hz j)
    exact (Complex.arg_coe_angle_toReal_eq_arg _).symm.trans
      (h'.trans (Real.Angle.toReal_coe_eq_self_iff.mpr hc))
  refine ⟨w * star (turn^j)^e,turn^j*z,?_,?_,?_⟩
  · have hh : turn^j * star (turn^j) = 1 := by rw [← norm_eq_mul_conj,turn_norm]; simp
    rw [h,mul_pow]
    calc
      _ = w * (turn^j * star (turn^j))^e * z^e := by rw [hh,one_pow,mul_one]
      _ = _ := by rw [mul_pow]; ring
  · rw [Zsqrtd.norm_mul, ← star_pow,norm_conj,← pow_mul,turn_norm,mul_one]
  · unfold liftPhase
    rw [heq]
    exact hg

private theorem lift_coe (h : point a = w*z^e) :
    (liftPhase e a z : Real.Angle) = (angle w : Real.Angle) := by
  have hn : w * z^e ≠ 0 := by
    rw [← h]
    intro he
    simpa [point] using congrArg Zsqrtd.im he
  have hw := GaussianInt.toComplex_eq_zero.not.mpr (left_ne_zero_of_mul hn)
  have hz := GaussianInt.toComplex_eq_zero.not.mpr (right_ne_zero_of_mul hn)
  rw [map_pow] at hz
  unfold liftPhase angle
  rw [h, GaussianInt.toComplex_mul, map_pow, Real.Angle.coe_sub, ← nsmul_eq_mul,
    Real.Angle.coe_nsmul, Complex.arg_mul_coe_angle hw hz, Complex.arg_pow_coe_angle,
    add_sub_cancel_right]

private def bin (x : ℝ) := ⌊x / (π/2)⌋₊

private theorem bin_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : bin x = bin y) : |x-y| < π/2 := by
  have step {s t : ℝ} (ht : 0 ≤ t) (hs : bin s = bin t) : s-t < π/2 := by
    have h₁ : (bin t : ℝ) * (π/2) ≤ t :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    have h₂ : s < ((bin s : ℝ)+1) * (π/2) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    rw [hs] at h₂
    linarith only [h₁,h₂]
  exact abs_lt.mpr ⟨by linarith only [step hx h.symm],step hy h⟩

private theorem same_lift (ha : point a = w*z^e) (hb : point b = u*v^e)
    (hp : 0 < w.norm) (hn : w.norm = u.norm) (hd : w.norm ∣ (b:ℤ)-a)
    (hc : |liftPhase e a z - liftPhase e b v| < π/2) :
    w = u ∧ liftPhase e a z = liftPhase e b v := by
  have hw := GaussianInt.toComplex_eq_zero.not.mpr (GaussianInt.norm_pos.mp hp)
  have hu := GaussianInt.toComplex_eq_zero.not.mpr (GaussianInt.norm_pos.mp (hn ▸ hp : 0 < u.norm))
  have hs : ((star u : GaussianInt) : ℂ) ≠ 0 := by
    rw [GaussianInt.toComplex_star]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hu
  have hangle : angle (w * star u) = liftPhase e a z - liftPhase e b v := by
    have h₁ : (angle (w * star u) : Real.Angle) =
        ((liftPhase e a z - liftPhase e b v : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub,lift_coe ha,lift_coe hb]
      unfold angle
      rw [GaussianInt.toComplex_mul,Complex.arg_mul_coe_angle hw hs,
        GaussianInt.toComplex_star,Complex.arg_conj_coe_angle,sub_eq_add_neg]
    have h₂ := abs_lt.mp hc
    exact (Complex.arg_coe_angle_toReal_eq_arg _).symm.trans
      ((congrArg Real.Angle.toReal h₁).trans (Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩))
  have hr : 0 < (w * star u).re := by
    rw [← hangle] at hc
    have hh := (Complex.abs_arg_lt_pi_div_two_iff.mp hc).resolve_right
      (by rw [GaussianInt.toComplex_mul]; exact mul_ne_zero hw hs)
    rw [← GaussianInt.intCast_re] at hh
    exact_mod_cast hh
  have eq := same_divisor_of_pos ⟨_,ha⟩ ⟨_,hb⟩ hn hp hr hd
  subst u
  rw [← norm_eq_mul_conj] at hangle
  have hh : angle (w.norm : GaussianInt) = 0 := by
    unfold angle
    rw [map_intCast,← Complex.ofReal_intCast,Complex.arg_ofReal_of_nonneg (by positivity)]
  exact ⟨rfl,sub_eq_zero.mp (hangle.symm.trans hh)⟩

private theorem same_lift_growth (he : 2 ≤ e) (hw : 0 < w.norm)
    (hs : liftPhase e a z = liftPhase e b v) (ha : point a = w*z^e)
    (hb : point b = w*v^e) (hp : 0 < a) (hq : 0 < b)
    (hlt : a < b) : 2*a < b ∧ w.norm * (a:ℤ)^(e-1) < b := by
  have h : (angle z - angle v) * e = angle (point a) - angle (point b) := by
    unfold liftPhase at hs
    linarith only [hs]
  have hd : |(angle z - angle v) * e| < π/2 := by
    rw [h]
    obtain ⟨h₁,h₂⟩ := point_angle hp
    obtain ⟨h₃,h₄⟩ := point_angle hq
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine cone_growth he hw ?_ ha hb hp hlt
  intro i hi
  have hr := argument_prefix_real hd i (by omega)
  have h₂ := argument_prefix_real hd (i+i) (by omega)
  rw [pow_add,re_mul] at h₂
  apply (sq_le_sq.mp ?_).trans (abs_of_nonneg hr).le
  nlinarith only [h₂]

/-- Only the last coordinate of the record changes with the choice of scale. -/
private theorem power_count_by {T m : ℕ} (he₂ : 2 ≤ e) (hk : 0 < k) (level : ℕ → ℕ)
    (hb : ∀ n ≤ T, level n < m)
    (hstep : ∀ a b : ℕ, 0 < a → a < b → 2*a < b → k*a^(e-1) < b → level a < level b) :
    (powers squarePlusOne T k e).card ≤ e * k.divisors.card * m := by
  let S := powers squarePlusOne T k e
  have factors (n : ℕ) (hn : n ∈ S) : ∃ w z : GaussianInt,
      point n = w*z^e ∧ w.norm = (k:ℤ) ∧
      0 ≤ liftPhase e n z ∧ liftPhase e n z < e * (π/2) := by
    obtain ⟨hh,t,h⟩ := mem_filter.mp hn
    obtain ⟨w,z,hw,hk'⟩ := power_encoding_exact he₂ h
    obtain ⟨u,v,hu,hn',hl⟩ := normalized (mem_Icc.mp hh).1 he₂ hw
    exact ⟨u,v,hu,hn'.trans hk',hl⟩
  choose! w z he hn h₁ h₂ using factors
  let R := classes squarePlusOne k
  let key (n : ℕ) := (n%k,bin (liftPhase e n (z n)),level n)
  have hi : S.card ≤ (R ×ˢ range e ×ˢ range m).card := by
    apply card_le_card_of_injOn key
    · intro n h
      obtain ⟨hw,t,ht⟩ := mem_filter.mp h
      have hr : n%k ∈ R :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),n,rfl,t^e,ht⟩
      have hg : bin (liftPhase e n (z n)) < e :=
        (Nat.floor_lt (div_nonneg (h₁ n h) (by positivity))).mpr
          ((div_lt_iff₀ (by positivity)).mpr (h₂ n h))
      exact mem_product.mpr ⟨hr,mem_product.mpr ⟨mem_range.mpr hg,mem_range.mpr
        (hb n (mem_Icc.mp hw).2)⟩⟩
    intro a ha b hb hh
    simp only [key,Prod.mk.injEq] at hh
    obtain ⟨hr,hz,hl⟩ := hh
    have hp : 0 < (w a).norm := by rw [hn a ha]; exact_mod_cast hk
    have hd : (w a).norm ∣ (b:ℤ)-a := by rw [hn a ha]; exact Nat.modEq_iff_dvd.mp hr
    obtain ⟨eq,hs⟩ := same_lift (he a ha) (he b hb) hp ((hn a ha).trans (hn b hb).symm)
      hd (bin_close (h₁ a ha) (h₁ b hb) hz)
    have h := he b hb
    rw [← eq] at h
    have ha₀ := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb₀ := (mem_Icc.mp (mem_filter.mp hb).1).1
    rcases lt_trichotomy a b with hlt|hab|hlt
    · obtain ⟨hd,hk'⟩ := same_lift_growth he₂ hp hs (he a ha) h ha₀ hb₀ hlt
      rw [hn a ha] at hk'
      exact ((hstep a b ha₀ hlt hd (by exact_mod_cast hk')).ne hl).elim
    · exact hab
    obtain ⟨hd,hk'⟩ := same_lift_growth he₂ hp hs.symm h (he a ha) hb₀ ha₀ hlt
    rw [hn a ha] at hk'
    exact ((hstep b a hb₀ hlt hd (by exact_mod_cast hk')).ne hl.symm).elim
  apply hi.trans
  simp only [card_product,card_range]
  apply (Nat.mul_le_mul_right _ (classes_sharp hk)).trans
  exact le_of_eq (by ring)

/-- The residue specifies the associate class, while the e bins distinguish
the normalized arguments within that class. A record cannot repeat in a dyadic interval. -/
theorem power_count_sharp {T : ℕ} (he₂ : 2 ≤ e) (hk : 0 < k) :
    (powers squarePlusOne T k e).card ≤
      e * k.divisors.card * (Nat.log 2 T+1) := by
  refine power_count_by he₂ hk (Nat.log 2) (fun _ hn => Nat.lt_succ_of_le
    (Nat.log_mono_right hn)) ?_
  intro a b ha _ h _
  refine Nat.le_log_of_pow_le (by decide) ?_
  rw [pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 ha.ne')).trans h.le

/-- From the second occurrence onward the logarithm of the input
grows by a factor of at least e−1. The extra slot is for n = 1. -/
theorem power_count_log_log {T : ℕ} (he : 3 ≤ e) (hk : 0 < k) :
    (powers squarePlusOne T k e).card ≤
      e * k.divisors.card * (Nat.log (e-1) (Nat.log 2 T)+2) := by
  let level (n : ℕ) := if 2 ≤ n then Nat.log (e-1) (Nat.log 2 n)+1 else 0
  refine power_count_by (by omega) hk level ?_ ?_
  · intro n hn
    have hh : Nat.log (e-1) (Nat.log 2 n) ≤ Nat.log (e-1) (Nat.log 2 T) :=
      Nat.log_mono_right (Nat.log_mono_right hn)
    unfold level
    split <;> omega
  intro a b ha hab _ hg
  unfold level
  rw [ite_eq_left (show 2 ≤ b by omega)]
  split
  · rename_i ha'
    have hl : 0 < Nat.log 2 a := Nat.le_log_of_pow_le (by decide) (by simpa using ha')
    apply Nat.succ_lt_succ
    apply Nat.le_log_of_pow_le (by omega : 1 < e-1)
    rw [pow_succ]
    refine Nat.le_log_of_pow_le (by decide) ?_
    rw [pow_mul]
    have h : 2 ^ ((e-1)^Nat.log (e-1) (Nat.log 2 a)) ≤ a :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self (e-1) hl.ne')).trans
        (Nat.pow_log_le_self 2 ha.ne')
    exact (Nat.pow_le_pow_left h _).trans ((Nat.le_mul_of_pos_left _ hk).trans hg.le)
  exact Nat.succ_pos _

end NumberTheory.Counting.RadicalValues
