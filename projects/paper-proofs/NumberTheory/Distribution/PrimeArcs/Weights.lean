module

public import NumberTheory.Distribution.PrimeArcs.Valuations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential weights for the two valuation choices

Only a coarse bound is needed on the contribution from either side.
For every odd prime the geometric ratio is at most 2/p.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

variable {d j : ℕ}

def weight (d N p n : ℕ) := exp (log 2 * displacement d N p n)
def relative (d N p n : ℕ) := weight d N p n / (1-2/(p:ℝ))

def tailWeight (j m : ℕ) := (2:ℝ)^m * bit (j ≤ m)

theorem weight_pos (d N p n : ℕ) : 0 < weight d N p n := exp_pos _

theorem geom_tail {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (j N : ℕ) :
    ∑ i ∈ Icc j N, a^i ≤ a^j/(1-a) := by
  rw [show Icc j N = Ico j (N+1) by ext; simp,sum_Ico_eq_sum_range]
  simp only [pow_add,←mul_sum]
  rw [le_div_iff₀ (by linarith : 0 < 1-a),mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

private theorem tail_average (hp : 3 ≤ p) (hd : p.Coprime d) (b j N : ℕ) :
    avg (p^N) (fun n => tailWeight j (cap N p (d*n+b))) ≤
      (2/(p:ℝ))^j/(1-2/p) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < p := by omega
  have hl : 2/(p:ℝ) < 1 := (div_lt_one (by positivity : (0:ℝ)<p)).mpr (by linarith)
  have he (m : ℕ) (hm : m ≤ N) : tailWeight j m =
      ∑ i ∈ Icc j N, 2^i * bit (m = i) := by
    by_cases h : j ≤ m
    · rw [sum_eq_single_of_mem m (mem_Icc.mpr ⟨h,hm⟩),tailWeight,bit_yes h,bit_yes rfl]
      intro i _ hi
      rw [bit_no (Ne.symm hi),mul_zero]
    rw [tailWeight,bit_no h,mul_zero]
    symm
    refine sum_eq_zero fun i hi => ?_
    rw [bit_no (show m ≠ i by obtain ⟨_,_⟩ := mem_Icc.mp hi; omega),mul_zero]
  simp_rw [fun n => he _ (cap_le N p (d*n+b))]
  rw [avg_sum]
  apply le_trans _ (geom_tail (by positivity) hl j N)
  refine sum_le_sum fun i hi => ?_
  rw [mul_avg,div_pow]
  exact (mul_le_mul_of_nonneg_left (avg_exact hpos hd (mem_Icc.mp hi).2 b)
    (by positivity : (0:ℝ) ≤ 2^i)).trans_eq (by ring)

private theorem weight_value (hp : 3 ≤ p) (d N n : ℕ) :
    weight d N p n ≤ 2 ^ cap N p n := by
  have ha : (3:ℝ) ≤ p := by exact_mod_cast hp
  have ht : displacement d N p n ≤ cap N p n := by
    rw [displacement,div_le_iff₀ (by linarith : (0:ℝ)<p)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) (cap N p (d*n+1)),
      Nat.cast_nonneg (α := ℝ) (cap N p n),ha]
  rw [weight,←exp_log (by norm_num : (0:ℝ)<2),←exp_natCast_mul,log_exp,
    exp_le_exp,mul_comm _ (log 2)]
  exact mul_le_mul_of_nonneg_left ht (log_nonneg (by norm_num))

def occupied (j d N p n : ℕ) :=
  bit (j ≤ cap N p n ∨ j ≤ cap N p (d*n+1))

theorem occupied_bound (h₃ : 3 ≤ p)
    (hd : p.Coprime d) (N j : ℕ) :
    unitMass N (weight d N) p (occupied j d N p) ≤ 2*((2/(p:ℝ))^j/(1-2/p)) := by
  have hb := tail_average h₃ (Nat.coprime_one_right p) 0 j N
  simp only [one_mul,add_zero] at hb
  rw [two_mul]
  apply le_trans _ (add_le_add hb (tail_average h₃ hd 1 j N))
  rw [← avg_add]
  refine avg_mono fun i => ?_
  have ht (u : ℕ) : 0 ≤ tailWeight j u := mul_nonneg (by positivity) (bit_nonneg _)
  dsimp only [occupied]
  by_cases h : j ≤ cap N p i ∨ j ≤ cap N p (d*i+1)
  · rw [bit_yes h,mul_one]
    apply (weight_value h₃ d N i).trans
    by_cases h' : j ≤ cap N p i
    · apply le_add_of_le_of_nonneg _ (ht _)
      rw [tailWeight,bit_yes h',mul_one]
    apply le_add_of_nonneg_of_le (ht _)
    rw [tailWeight,bit_yes (h.resolve_left h'),mul_one]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [bit_no h,mul_zero]
  exact add_nonneg (ht _) (ht _)

theorem fraction_pos (h₃ : 3 ≤ p) : 0 < 1-2/(p:ℝ) := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast h₃
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr (by linarith))

theorem weight_mod (d N : ℕ) :
    Periodic N (weight d N) s := by
  intro p _ i j he
  rw [weight,weight,displacement_mod d he]

private theorem first_event (p d N n : ℕ) :
    active (displacement d N p n) ≤ occupied 1 d N p n := by
  unfold active occupied
  by_cases h : 1 ≤ cap N p n ∨ 1 ≤ cap N p (d*n+1)
  · rw [bit_yes h]; exact bit_le _
  have h₁ : cap N p n = 0 := by omega
  have h₂ : cap N p (d*n+1) = 0 := by omega
  simp [displacement,h₁,h₂]

private theorem second_event (p d N n : ℕ) :
    repeated p (displacement d N p n) ≤ occupied 2 d N p n := by
  unfold repeated occupied
  by_cases h : 2 ≤ cap N p n ∨ 2 ≤ cap N p (d*n+1)
  · rw [bit_yes h]; exact bit_le _
  have h₁ : cap N p n = 0 ∨ cap N p n = 1 := by omega
  have h₂ : cap N p (d*n+1) = 0 ∨ cap N p (d*n+1) = 1 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    simp [displacement,h₁,h₂,abs_div]

private theorem local_bound (h₃ : 3 ≤ p) (hd : p.Coprime d)
    {f : ℕ → ℝ} (hf : ∀ n, f n ≤ occupied j d N p n) :
    unitMass N (relative d N) p f ≤ 2*(2/(p:ℝ))^j/(1-2/p)^2 := by
  have hh : unitMass N (weight d N) p f ≤ unitMass N (weight d N) p (occupied j d N p) :=
    avg_mono fun n => mul_le_mul_of_nonneg_left (hf n) (weight_pos ..).le
  rw [unitMass,show (fun n => relative d N p n * f n) =
    (fun n => (weight d N p n * f n)*(1-2/(p:ℝ))⁻¹) from
    funext fun n => by rw [relative]; ring,avg_mul]
  apply (mul_le_mul_of_nonneg_right (hh.trans (occupied_bound h₃ hd N j))
    (inv_nonneg.mpr (fraction_pos h₃).le)).trans_eq
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem control (hs : ∀ p ∈ s, Nat.Prime p ∧ p.Coprime d ∧
    9 ≤ p ∧ δ ≤ 1/(2*(p:ℝ))) (hn : 0 < N) :
    Control N (displacement d N) (relative d N) s δ where
  prime _ hp := (hs _ hp).1
  size _ hp := (hs _ hp).2.2
  pv _ _ _ _ he := displacement_mod d he
  pw p hp i j he := by rw [relative,relative,weight,weight,displacement_mod d he]
  pos p hp n := div_nonneg (weight_pos ..).le
    (fraction_pos ((by decide : 3 ≤ 9).trans (hs _ hp).2.2.1)).le
  empty p hp := by
    obtain ⟨ha,hb,h₉,_⟩ := hs p hp
    have he (n : ℕ) : relative d N p n * bit (displacement d N p n = 0) =
        bit (displacement d N p n = 0) * (1-2/(p:ℝ))⁻¹ := by
      by_cases h : displacement d N p n = 0
      · simp [h,relative,weight]
      rw [bit_no h,mul_zero,zero_mul]
    simp only [unitMass,he,avg_mul,avg_zero ha hb hn]
    rw [mul_inv_cancel₀ (fraction_pos (by omega : 3 ≤ p)).ne']
  first p hp := by
    obtain ⟨_,hc,h₉,_⟩ := hs p hp
    have hh : (9:ℝ) ≤ p := by exact_mod_cast h₉
    have hl : (1:ℝ)/2 ≤ 1-2/p := by
      have : 2/(p:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)
      linarith
    apply (local_bound (by omega) hc (fun n => first_event p d N n)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < (1/2)^2)
      (pow_le_pow_left₀ (by norm_num) hl 2)).trans
    have : (0:ℝ) < p := by linarith
    field_simp
    norm_num
  second p hp := by
    obtain ⟨_,hc,h₉,_⟩ := hs p hp
    have hh : (9:ℝ) ≤ p := by exact_mod_cast h₉
    have hl : (1:ℝ)/2 ≤ 1-2/p := by
      have : 2/(p:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)
      linarith
    apply (local_bound (by omega) hc (fun n => second_event p d N n)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < (1/2)^2)
      (pow_le_pow_left₀ (by norm_num) hl 2)).trans
    exact le_of_eq (by ring)

theorem weight_average (h₃ : 3 ≤ p) (hd : p.Coprime d) (N : ℕ) :
    avg (p^N) (weight d N p) ≤ 1+12/(p:ℝ) := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast h₃
  have hb : (1:ℝ)/3 ≤ 1-2/p := by
    have : 2/(p:ℝ) ≤ 2/3 := (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr (by linarith)
    linarith
  have h₀ : (0:ℝ) < p := by linarith
  have hp : 0 < p := by omega
  have hu : unitMass N (weight d N) p (occupied 1 d N p) ≤ 12/(p:ℝ) := by
    apply (occupied_bound h₃ hd N 1).trans
    apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hb)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  apply le_trans _ (add_le_add (avg_const (pow_pos hp N) 1).le hu)
  rw [unitMass,←avg_add]
  refine avg_mono fun i => ?_
  have hi := weight_pos d N p i
  by_cases hx : displacement d N p i = 0
  · rw [show weight d N p i = 1 by simp [weight,hx]]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_one (bit_nonneg _))
  have hf := first_event p d N i
  rw [active,bit_yes hx] at hf
  linarith only [mul_le_mul_of_nonneg_left hf hi.le]

end NumberTheory.Distribution.PrimeArcs
