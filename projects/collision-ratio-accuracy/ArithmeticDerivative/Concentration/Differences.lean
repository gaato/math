module

public import ArithmeticDerivative.Concentration.Support

/-!
# Every interval of normalized differences has positive density
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns
open NumberTheory.Distribution
open Finset Filter

variable {h B q e : ℕ} {x y z : ℝ}

/-- On the constructed progression the leading factors of n and n+h
are q^e and h+1. Each residual form is in a reduced residue class. -/
structure ShiftData (h B q e s u : ℕ) : Prop where
  eq : (h+1)*B*s + 1 = q^e*u
  left : ((h+1)*B).Coprime u
  right : (B*q^e).Coprime (B*s+1)

theorem shift_data (hh : 0 < h) (hb : 0 < B) (hq : q.Prime) (hl : (h+1)*B < q) (e : ℕ) :
    ∃ s u, ShiftData h B q e s u := by
  have hc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hl)
  obtain ⟨s,hs,ht⟩ := NumberTheory.linear_residue (pow_pos hq.pos e) (hc.pow_left e) 1
  have hd : q^e ∣ (h+1)*B*s+1 := by rw [add_comm]; exact (ht s).mpr (Nat.mod_eq_of_lt hs)
  obtain ⟨u,he⟩ := hd
  have hv (a b : ℕ) : a.Coprime (a*b+1) := by
    rw [Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  refine ⟨s,u,he,?_,(hv B s).mul_left ?_⟩
  · exact Nat.Coprime.of_dvd_right (he.symm ▸ dvd_mul_left u (q^e)) (hv _ s)
  rcases e.eq_zero_or_pos with rfl|he'
  · simp
  apply Nat.Coprime.pow_left
  rw [hq.coprime_iff_not_dvd]
  intro hd
  have ha : q ∣ (h+1)*B*s+1 := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he'.ne') _
  have ht : q ∣ (h+1)*B*s+1 + h := by
    rw [show (h+1)*B*s+1 + h = (h+1)*(B*s+1) by ring]
    exact dvd_mul_of_dvd_right hd _
  exact Nat.not_dvd_of_pos_of_lt hh (by nlinarith) ((Nat.dvd_add_iff_right ha).mpr ht)

variable {s u : ℕ}

theorem ShiftData.value (hs : ShiftData h B q e s u) (hq : q.Prime) (i : ℕ) :
    gapSlope h ((h+1)*B*q^e*i+((h+1)*B*s + 1)) =
      (L (h+1):ℝ) - L (q^e) + ((L (B*q^e*i+(B*s+1)):ℝ) - L ((h+1)*B*i+u)) := by
  have hp := hq.pos
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < q^e*u by rw [← hs.eq]; positivity)
  have hn : (h+1)*B*q^e*i+((h+1)*B*s+1) = q^e*((h+1)*B*i+u) := by rw [hs.eq]; ring
  have ht : (h+1)*B*q^e*i+((h+1)*B*s+1)+h = (h+1)*(B*q^e*i+(B*s+1)) := by ring
  rw [gapSlope,ht,hn,L_mul (by positivity) (by positivity),L_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem gap_attains (hh : 0 < h) (hz : z ≤ 0) : Attains (gapSlope h) z := by
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨B,hb,hmul⟩ := small_progressions ht
  obtain ⟨q,e,hq,hl,hu⟩ := approximate_power ((h+1)*B) (sub_nonneg.mpr
    (hz.trans (L_nonneg (h+1)))) ht
  obtain ⟨s,u,hd⟩ := shift_data hh hb hq hl e
  have hp := hq.pos
  refine ⟨(h+1)*B*q^e,(h+1)*B*s+1,by positivity,?_⟩
  filter_upwards [hmul ((h+1)*B) (by positivity) (dvd_mul_left B (h+1)) u hd.left,
    hmul (B*q^e) (by positivity) (dvd_mul_right B (q^e)) _ hd.right] with N ha hb'
  have hm (i : ℕ) :
      |gapSlope h ((h+1)*B*q^e*i+((h+1)*B*s+1)) - z| ≤
      (L ((h+1)*B*i+u):ℝ) + (L (B*q^e*i+(B*s+1)):ℝ) + ε/3 := by
    rw [hd.value hq,abs_le]
    rw [abs_lt] at hu
    constructor <;> linarith only [hu,L_nonneg ((h+1)*B*i+u),L_nonneg (B*q^e*i+(B*s+1))]
  refine (sum_le_sum fun i _ => hm i).trans_lt ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith only [ha,hb']

theorem gap_support (hh : 0 < h) : StrictMono (cdf (gapSlope h)) := by
  have hl : HasLaw (gapSlope h) := differences hh
  have h₀ (x y : ℝ) (hxy : x < y) (hz : x+y ≤ 0) :
      cdf (gapSlope h) x < cdf (gapSlope h) y :=
    (gap_attains hh (z := (x+y)/2) (by linarith)).positive hl (by linarith) (by linarith)
  intro x y hxy
  by_cases ht : x+y ≤ 0
  · exact h₀ x y hxy ht
  rw [gap_symmetry hh x,gap_symmetry hh y]
  exact sub_lt_sub_left (h₀ (-y) (-x) (by linarith) (by linarith)) 1

/-- The limiting density is independent of the constant offset. -/
theorem difference_interval (hh : 0 < h) (hxy : x < y) (w : ℝ) :
    0 < cdf (gapSlope h) y - cdf (gapSlope h) x ∧
    Density (fun n : ℕ =>
      x*n+w < (D (n+h):ℝ) - D n ∧ (D (n+h):ℝ) - D n ≤ y*n+w)
      (cdf (gapSlope h) y - cdf (gapSlope h) x) := by
  refine ⟨sub_pos.mpr (gap_support hh hxy),?_⟩
  refine density_sub (difference_le hh y w) (difference_le hh x w) fun n => ?_
  rcases le_or_gt ((D (n+h):ℝ) - D n) (x*n+w) with hn|hn
  · have ht := hn.trans (add_le_add_left (mul_le_mul_of_nonneg_right hxy.le (Nat.cast_nonneg n)) w)
    simp [hn,ht,hn.not_gt]
  simp [hn,hn.not_ge]

theorem difference_open (hh : 0 < h) (hxy : x < y) (w : ℝ) :
    Density (fun n : ℕ => x*n+w < (D (n+h):ℝ)-D n ∧ (D (n+h):ℝ)-D n < y*n+w)
      (cdf (gapSlope h) y - cdf (gapSlope h) x) := by
  apply (difference_interval hh hxy w).2.change
  refine (relation one_pos hh (u := -1) (by decide) 1 y w).subzero ?_
  filter_upwards with n hn
  simp only [one_mul,Int.cast_neg,Int.cast_one,neg_mul]
  have he : (D (n+h):ℝ) - D n = y*n+w := by
    by_contra hh
    apply hn
    exact and_congr_right fun _ => ⟨fun hv => hv.lt_of_ne hh,le_of_lt⟩
  linarith only [he]

end ArithmeticDerivative.Concentration
