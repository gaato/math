module

public import NumberTheory.Distribution.Moving.Exposure
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freezing the threshold at the first point of a gap

There are two boundary effects. A word can cross the end of the window,
or cross one of the finitely many residue thresholds. Both costs are
bounded independently of the mesh. Each changed bit affects at most
one word per offset.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset

variable {s t : ℝ} {w : ℕ → ℝ} {G F : ℕ → Prop} {l P M H i : ℕ}

private theorem near_count (H b l : ℕ) :
    (∑ i ∈ Ioc 0 H, bit (i ≤ b ∧ b < i+l)) ≤ (l:ℝ) := by
  have he (i : ℕ) : bit (i ≤ b ∧ b < i+l) = if i ≤ b ∧ b < i+l then (1:ℝ) else 0 := by
    split <;> simp_all
  simp_rw [he]
  rw [sum_boole]
  have hs : (Ioc 0 H).filter (fun i => i ≤ b ∧ b < i+l) ⊆ Ioc (b-l) b := by
    intro i hi
    simp only [mem_filter,mem_Ioc] at hi ⊢
    omega
  have hc := card_le_card hs
  rw [Nat.card_Ioc] at hc
  exact_mod_cast (show ((Ioc 0 H).filter (fun i => i ≤ b ∧ b < i+l)).card ≤ l by omega)

private theorem word_match (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P)
    (hmod : ∀ i j, i ≡ j [MOD P] → w i = w j)
    (hG : ∀ v, G v ↔ t < v / s ∧ v ≤ M ∧ F v)
    (hi : (i:ℝ)/s ≤ 2*t) (hend : i+l ≤ M)
    (hcut : ∀ r ∈ range P, ¬(i ≤ ⌊w r*s⌋₊ ∧ ⌊w r*s⌋₊ < i+l))
    (hgood : ∀ j ∈ range (l+1), F (i+j) ↔ (↑(i+j):ℝ) ≤ w (i+j)*s) :
    word G l i ↔ exposed t w l (i/s) i := by
  by_cases ht : t < i/s
  · have hh (j : ℕ) (hj : j ≤ l) : G (i+j) ↔ (i:ℝ)/s ≤ w (i+j) := by
      have hi' : t < (↑(i+j):ℝ)/s := ht.trans_le (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right i j) hs.le)
      rw [hG, and_iff_right hi', and_iff_right (show i+j ≤ M by omega),
        hgood j (by simpa using hj),div_le_iff₀ hs]
      have hp := mul_nonneg (hw (i+j)) hs.le
      rw [← Nat.le_floor_iff hp,← Nat.le_floor_iff hp]
      have h := hcut ((i+j)%P) (mem_range.mpr (Nat.mod_lt _ hP))
      rw [hmod _ _ (Nat.mod_modEq ..)] at h
      omega
    have h0 := hh 0 (Nat.zero_le _)
    simp only [add_zero] at h0
    simp only [exposed,ht,hi,true_and,word,h0,hh l le_rfl]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => not_congr (hh j (mem_Ico.mp hj).2.le)
  have hg : ¬G i := fun h => ht ((hG i).mp h).1
  simp [word,exposed,hg,ht]

private theorem entry_bound (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P)
    (hmod : ∀ i j, i ≡ j [MOD P] → w i = w j)
    (hG : ∀ v, G v ↔ t < v / s ∧ v ≤ M ∧ F v)
    (hi : (i:ℝ)/s ≤ 2*t) (hb : i ≤ H) (hM : H ≤ M+2) :
    |bit (word G l i) - bit (exposed t w l (i/s) i)| ≤
      bit (i ≤ H ∧ H < i+(l+2)) +
      (∑ r ∈ range P, bit (i ≤ ⌊w r*s⌋₊ ∧ ⌊w r*s⌋₊ < i+l)) +
      ∑ j ∈ range (l+1), |bit (F (i+j)) - bit ((↑(i+j):ℝ) ≤ w (i+j)*s)| := by
  have h1 (A B : Prop) : |bit A - bit B| ≤ 1 := by
    by_cases ha : A <;> by_cases hb' : B <;> simp [ha,hb']
  have hx := sum_nonneg (s := range P) (fun r _ =>
    bit_nonneg (i ≤ ⌊w r*s⌋₊ ∧ ⌊w r*s⌋₊ < i+l))
  have hy := sum_nonneg (s := range (l+1)) (fun j _ =>
    abs_nonneg (bit (F (i+j)) - bit ((↑(i+j):ℝ) ≤ w (i+j)*s)))
  have hz := bit_nonneg (i ≤ H ∧ H < i+(l+2))
  by_cases he : i+l ≤ M
  · by_cases hc : ∀ r ∈ range P, ¬(i ≤ ⌊w r*s⌋₊ ∧ ⌊w r*s⌋₊ < i+l)
    · by_cases hg : ∀ j ∈ range (l+1), F (i+j) ↔ (↑(i+j):ℝ) ≤ w (i+j)*s
      · rw [word_match hs hw hP hmod hG hi he hc hg,sub_self,abs_zero]
        exact add_nonneg (add_nonneg hz hx) hy
      push Not at hg
      obtain ⟨j,hj,hj'⟩ := hg
      refine (h1 ..).trans ((le_trans ?_ (single_le_sum
        (fun k _ => abs_nonneg (bit (F (i+k)) - bit ((↑(i+k):ℝ) ≤ w (i+k)*s))) hj)).trans
          (le_add_of_nonneg_left (add_nonneg hz hx)))
      by_cases h : F (i+j) <;> simp_all
    push Not at hc
    obtain ⟨r,hr,hr'⟩ := hc
    refine (h1 ..).trans (le_trans ?_ (le_add_of_nonneg_right hy))
    refine le_trans ?_ (le_add_of_nonneg_left hz)
    simpa only [bit_yes hr'] using single_le_sum (fun r _ =>
      bit_nonneg (i ≤ ⌊w r*s⌋₊ ∧ ⌊w r*s⌋₊ < i+l)) hr
  refine (h1 ..).trans (le_trans ?_ (le_add_of_nonneg_right hy))
  rw [bit_yes (show i ≤ H ∧ H < i+(l+2) by omega)]
  exact le_add_of_nonneg_right hx


theorem freezing (hs : 0 < s) (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P)
    (hmod : ∀ i j, i ≡ j [MOD P] → w i = w j)
    (hG : ∀ v, G v ↔ t < v / s ∧ v ≤ M ∧ F v)
    (hM : M ≤ ⌊2*t*s⌋₊) (hM' : ⌊2*t*s⌋₊ ≤ M+2)
    (hl : (l:ℝ) ≤ t*s) :
    |(∑ i ∈ Ioc 0 M, bit (word G l i)) -
      ∑ i ∈ Ioc 0 ⌊2*t*s⌋₊, bit (exposed t w l (i/s) i)| ≤
      (l+2:ℝ) + P*l + (l+1:ℝ) *
      ∑ v ∈ Ioc 0 ⌊3*t*s⌋₊, |bit (F v) - bit ((v:ℝ) ≤ w v*s)| := by
  have hC : ⌊2*t*s⌋₊ + l ≤ ⌊3*t*s⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*t*s by positivity)]
  have he : (∑ i ∈ Ioc 0 M, bit (word G l i)) = ∑ i ∈ Ioc 0 ⌊2*t*s⌋₊, bit (word G l i) := by
    apply sum_subset (Ioc_subset_Ioc_right hM)
    intro i hi h
    exact bit_no fun hg => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,((hG i).mp hg.1).2.1⟩)
  rw [he,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun i hi => entry_bound (l := l) hs hw hP hmod hG
    ((div_le_iff₀ hs).mpr ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hi).2))
      (mem_Ioc.mp hi).2 hM')
  rw [sum_add_distrib,sum_add_distrib]
  apply add_le_add
  · apply add_le_add
    · simpa using near_count ⌊2*t*s⌋₊ ⌊2*t*s⌋₊ (l+2)
    rw [sum_comm]
    simpa using (sum_le_sum (s := range P) fun r _ => near_count ⌊2*t*s⌋₊ ⌊w r*s⌋₊ l)
  rw [sum_comm]
  let E (v : ℕ) := |bit (F v) - bit ((v:ℝ) ≤ w v*s)|
  have hx (j : ℕ) (hj : j ∈ range (l+1)) :
      (∑ i ∈ Ioc 0 ⌊2*t*s⌋₊, E (i+j)) ≤ ∑ v ∈ Ioc 0 ⌊3*t*s⌋₊, E v := by
    apply sum_le_sum_of_injOn (· + j) _ _ _ (fun _ _ _ => abs_nonneg _)
    · exact (add_left_injective j).injOn
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      simp only [mem_range,mem_Ioc] at hi hj ⊢
      omega
    exact fun _ _ => le_rfl
  simpa [E] using sum_le_sum hx


/-- A periodic model for the unwindowed predicate determines the
normalized count of consecutive pairs, up to the prescribed error. -/
theorem population_approx {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hp : ∀ n, 0 < a n)
    (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P)
    (hmod : ∀ i j, i ≡ j [MOD P] → w i = w j)
    {U F : ℕ → ℕ → Prop} {B : ℕ → ℕ} (l : ℕ) {ε : ℝ} (he : 0 < ε)
    (hU : ∀ᶠ n in atTop, ∀ v, U n v ↔ t < v / a n ∧ v ≤ B n ∧ F n v)
    (hB : ∀ᶠ n in atTop, B n ≤ ⌊2*t*a n⌋₊ ∧ ⌊2*t*a n⌋₊ ≤ B n+2)
    (hF : ∀ᶠ n in atTop, (∑ v ∈ Ioc 0 ⌊3*t*a n⌋₊,
        |bit (F n v) - bit ((v:ℝ) ≤ w v*a n)|) ≤ ε/(2*(l+1:ℝ))*a n) :
    ∀ᶠ n in atTop, |(∑ i ∈ Ioc 0 (B n), bit (word (U n) l i)) / a n -
      population t w l P| ≤ ε := by
  have hb := (tendsto_const_nhds (x := (l+2:ℝ)+P*l)).div_atTop ha
  have hi := exposure_limit ha hp ht hw hP hmod l
  filter_upwards [hU,hB,hF,hb.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)),
    Metric.tendsto_nhds.mp hi (ε/4) (by positivity),ha.eventually (eventually_ge_atTop (l/t:ℝ))]
    with n h₁ h₂ h₃ h₄ h₅ h₆
  rw [Real.dist_eq] at h₅
  apply le_trans (abs_sub_le _ ((∑ i ∈ Ioc 0 ⌊2*t*a n⌋₊, bit (exposed t w l (i / a n) i)) / a n) _)
  rw [← sub_div,abs_div,abs_of_pos (hp n)]
  have hl := (div_le_iff₀' ht).mp h₆
  have h := freezing (hp n) ht hw hP hmod h₁ h₂.1 h₂.2 hl
  have hx := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (l+1:ℝ) by positivity)
  rw [show (l+1:ℝ) * (ε / (2 * (l+1:ℝ)) * a n) = ε/2 * a n by field_simp] at hx
  have h' := (div_le_iff₀ (hp n)).mpr
    (show |(∑ i ∈ Ioc 0 (B n), bit (word (U n) l i)) -
       ∑ i ∈ Ioc 0 ⌊2*t*a n⌋₊, bit (exposed t w l (i/a n) i)| ≤ (3*ε/4)*a n by
      linarith [(div_lt_iff₀ (hp n)).mp h₄])
  linarith

end NumberTheory.Distribution.Moving
