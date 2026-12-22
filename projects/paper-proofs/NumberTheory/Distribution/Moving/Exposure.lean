module

public import NumberTheory.Distribution.Moving.Links
public import NumberTheory.Distribution.PrimeArcs.Reindex
import NumberTheory.Correlations.Congruences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lengths of the intervals that expose a fixed gap

Freeze the threshold at the position of the first point. At any fixed
residue, both endpoints survive and the interior disappears on a single
half-open interval. This also handles empty intervals and ties.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset PrimeArcs
variable {s : ℕ → ℝ} {t : ℝ} {w : ℕ → ℝ} {P : ℕ}

def exposed (t : ℝ) (w : ℕ → ℝ) (l : ℕ) (z : ℝ) (r : ℕ) :=
  (t < z ∧ z ≤ 2*t) ∧ word (fun i => z ≤ w i) l r

def upper (t : ℝ) (w : ℕ → ℝ) (l r : ℕ) :=
  min (2*t) (min (w r) (w (r+l)))

def lower (t : ℝ) (w : ℕ → ℝ) (l r : ℕ) :=
  min (upper t w l r)
    ((insert t ((Ico 1 l).image fun j => w (r+j))).sup' (insert_nonempty ..) id)

def width (t : ℝ) (w : ℕ → ℝ) (l r : ℕ) := upper t w l r - lower t w l r

def population (t : ℝ) (w : ℕ → ℝ) (l P : ℕ) := avg P (width t w l)

private theorem exposed_iff (t : ℝ) (w : ℕ → ℝ) (l r : ℕ) (z : ℝ) :
    exposed t w l z r ↔ lower t w l r < z ∧ z ≤ upper t w l r := by
  rw [lower,min_lt_iff,Finset.sup'_lt_iff]
  have h : (upper t w l r < z ∨
      ∀ i ∈ insert t ((Ico 1 l).image fun j => w (r+j)), id i < z) ∧ z ≤ upper t w l r ↔
      (∀ i ∈ insert t ((Ico 1 l).image fun j => w (r+j)), id i < z) ∧ z ≤ upper t w l r :=
    ⟨fun ⟨h,h'⟩ => ⟨h.resolve_left (not_lt.mpr h'),h'⟩,fun ⟨h,h'⟩ => ⟨.inr h,h'⟩⟩
  rw [h]
  simp only [upper,exposed,word,not_le,le_min_iff,forall_mem_insert,forall_mem_image,id_eq]
  tauto

private theorem residue_limit (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (hP : 0 < P) {u : ℝ} (hu : 0 ≤ u) (r : ℕ) :
    Tendsto (fun n => total (fun i => bit (i ≡ r [MOD P])) ⌊u*s n⌋₊ / s n)
      atTop (𝓝 (u / P)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hu).comp hs).div_const (P:ℝ)
  have he : Tendsto (fun n => total (fun i => bit (i ≡ r [MOD P])) ⌊u*s n⌋₊ / s n -
      (⌊u*s n⌋₊:ℝ) / s n / P) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hs)
    filter_upwards with n
    rw [Real.norm_eq_abs,div_right_comm _ (s n) (P:ℝ),← sub_div,abs_div,abs_of_pos (hp n)]
    exact div_le_div_of_nonneg_right (Correlations.residue_count hP r _) (hp n).le
  have hg := he.add h
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hg
  exact hg

private theorem residue_interval (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (hP : 0 < P) {u v b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b) (r : ℕ) :
    Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊b*s n⌋₊,
        bit ((u < i / s n ∧ i / s n ≤ v) ∧ i ≡ r [MOD P])) / s n)
      atTop (𝓝 ((v-u) / P)) := by
  have he (z : ℝ) (hz : 0 ≤ z) (hzb : z ≤ b) (n : ℕ) :
      total (fun i => bit (i ≡ r [MOD P])) ⌊z*s n⌋₊ =
      ∑ i ∈ Ioc 0 ⌊b*s n⌋₊, bit (i / s n ≤ z ∧ i ≡ r [MOD P]) := by
    have he' (i : ℕ) : (i:ℝ) / s n ≤ z ↔ i ≤ ⌊z*s n⌋₊ := by
      rw [div_le_iff₀ (hp n),Nat.le_floor_iff (mul_nonneg hz (hp n).le)]
    unfold total
    calc
      _ = ∑ i ∈ Ioc 0 ⌊z*s n⌋₊, bit (i / s n ≤ z ∧ i ≡ r [MOD P]) := by
        apply sum_congr rfl
        intro i hi
        simp [(he' i).mpr (mem_Ioc.mp hi).2]
      _ = _ := by
        apply sum_subset (Ioc_subset_Ioc_right (Nat.floor_mono (mul_le_mul_of_nonneg_right hzb (hp n).le)))
        intro i hi hi'
        exact bit_no fun h => hi' (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(he' i).mp h.1⟩)
  rw [sub_div]
  apply Tendsto.congr' _ ((residue_limit hs hp hP (hu.trans huv) r).sub (residue_limit hs hp hP hu r))
  filter_upwards with n
  simp only [he _ (hu.trans huv) hv, he _ hu (huv.trans hv),← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : (i:ℝ) / s n ≤ u
  · simp [h,h.trans huv,not_lt.mpr h]
  simp [h,lt_of_not_ge h]


private theorem exposed_limit (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P) (l r a : ℕ) :
    Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊2*t*s n⌋₊,
        bit (exposed t w l (i / s n) r ∧ i ≡ a [MOD P])) / s n)
      atTop (𝓝 (width t w l r / P)) := by
  have hu : 0 ≤ upper t w l r := le_min (by positivity) (le_min (hw _) (hw _))
  have hl : 0 ≤ lower t w l r :=
    le_min hu (ht.le.trans (le_sup' id (mem_insert_self ..)))
  simp only [exposed_iff,width]
  exact residue_interval hs hp hP hl (min_le_left ..) (min_le_left ..) a

theorem exposure_limit (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (hP : 0 < P)
    (hmod : ∀ i j, i ≡ j [MOD P] → w i = w j) (l : ℕ) :
    Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊2*t*s n⌋₊, bit (exposed t w l (i / s n) i)) / s n)
      atTop (𝓝 (population t w l P)) := by
  simp only [population,avg,sum_div]
  have h := tendsto_finsetSum (range P) (fun r _ => exposed_limit hs hp ht hw hP l r r)
  apply Tendsto.congr' _ h
  filter_upwards with n
  simp only [sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i % P) (mem_range.mpr (Nat.mod_lt _ hP))]
  · have hr : i ≡ i%P [MOD P] := (Nat.mod_modEq ..).symm
    have he : exposed t w l (i / s n) (i%P) ↔ exposed t w l (i / s n) i := by
      simp only [exposed,word,hmod _ _ hr,hmod _ _ (hr.add_right _)]
    rw [and_iff_left hr,he]
  intro r hr hn
  have hm : ¬ i ≡ r [MOD P] := fun h' => hn
    ((Nat.mod_eq_of_lt (mem_range.mp hr)).symm.trans h'.symm)
  simp [hm]


private theorem exposure_average (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (l P : ℕ) :
    Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊2*t*s n⌋₊,
      avg P (fun r => bit (exposed t w l (i / s n) r))) / s n)
      atTop (𝓝 (population t w l P)) := by
  have he (r : ℕ) :
      Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊2*t*s n⌋₊, bit (exposed t w l (i / s n) r)) / s n)
        atTop (𝓝 (width t w l r)) := by
    simpa [Nat.ModEq,Nat.mod_one] using exposed_limit hs hp ht hw (show 0 < 1 by decide) l r 0
  apply Tendsto.congr' _ ((tendsto_finsetSum (range P) (fun r _ => he r)).div_const (P:ℝ))
  filter_upwards with n
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

/-- An advantage at every fixed threshold transfers to the window average. -/
theorem population_compare {w₁ w₀ : ℕ → ℝ} (ht : 0 < t)
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₀ : ∀ i, 0 ≤ w₀ i) (l P : ℕ) {δ D : ℝ}
    (h : ∀ z ∈ Set.Ioc t (2*t), δ ≤
      D * avg P (fun i => bit (word (fun r => z ≤ w₁ r) l i)) -
      D * avg P (fun i => bit (word (fun r => z ≤ w₀ r) l i))) :
    t*δ ≤ D * population t w₁ l P - D * population t w₀ l P := by
  let a (n : ℕ) : ℝ := n+1
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hp : ∀ n, 0 < a n := by intro; unfold a; positivity
  have hI : Tendsto (fun n => (∑ i ∈ Ioc 0 ⌊2*t*a n⌋₊,
      bit (t < i / a n ∧ i / a n ≤ 2*t)) / a n) atTop (𝓝 t) := by
    simpa [Nat.ModEq,Nat.mod_one,show 2*t-t=t by ring] using
      residue_interval ha hp (show 0 < 1 by decide) ht.le
        (show t ≤ 2*t by linarith) le_rfl 0
  apply le_of_tendsto_of_tendsto' (hI.mul_const δ)
    (((exposure_average ha hp ht hw₁ l P).const_mul D).sub
      ((exposure_average ha hp ht hw₀ l P).const_mul D))
  intro n
  simp only [div_mul_eq_mul_div,← mul_div_assoc,← sub_div,sum_mul,mul_sum,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (hp n).le
  apply sum_le_sum
  intro i _
  by_cases hi : t < i / a n ∧ i / a n ≤ 2*t
  · simpa only [bit_yes trivial,one_mul,exposed,hi,true_and] using h (i / a n) hi
  simp [hi,exposed,avg]

end NumberTheory.Distribution.Moving
