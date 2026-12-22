module

public import ArithmeticDerivative.Concentration.Windows.PatternBounds
public import ArithmeticDerivative.Concentration.Windows.GapLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All positive dyadic gaps have a uniform positive lower frequency
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open DyadicPatterns (Holds mark samples mem_samples)
variable {l m k j K X x : ℕ} {a t u : ℝ} {s : Finset ℕ}

def ends (l i : ℕ) := decide (i = 0 ∨ i = l)

theorem endpoints (hl : 0 < l) (h : Holds s l k (ends l) x) :
    2^k*x ∈ starts s ∧ gap s (2^k*x) = 2^k*l := by
  rw [next_iff (by positivity)]
  have h₀ := h 0 (DyadicPatterns.mem_grid.mpr (Nat.zero_le _))
  have h₁ := h (2^k*l) (DyadicPatterns.mem_grid.mpr (mul_comm ..).le)
  have hq : 0 < 2^k := by positivity
  refine ⟨by simpa [mark,ends] using h₀,h₁.mpr ?_,?_⟩
  · simp [mark,ends,dvd_mul_right,Nat.mul_div_cancel_left _ hq]
  intro i hi h'
  obtain ⟨hi₀,hi₁⟩ := mem_Ico.mp hi
  have him := (h i (DyadicPatterns.mem_grid.mpr
    (hi₁.le.trans_eq (mul_comm ..)))).mp h'
  unfold mark at him
  split at him
  · rename_i hd
    have he := Nat.mul_div_cancel' hd
    simp only [ends,decide_eq_true_eq] at him
    rcases him with h|h
    · rw [h,mul_zero] at he
      omega
    rw [h] at he
    omega
  contradiction

theorem gap_card (m K : ℕ) (a : ℝ) (X k j : ℕ) (hl : 0 < l) :
    (occurrences m K a X k l (ends l)).card ≤
      ((starts (block m K a X)).filter fun i =>
        (gap (block m K a X) i:ℚ)/2^(k+j) = (l:ℚ)/2^j).card := by
  apply card_le_card_of_injOn (fun x => 2^k*x) _ (fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by positivity) h)
  intro x hx
  obtain ⟨h₀,h₁⟩ := endpoints hl (mem_samples.mp hx).2.2
  refine mem_filter.mpr ⟨h₀,?_⟩
  rw [h₁,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,
    mul_div_mul_left _ _ (by positivity)]

private theorem start_upper (m K : ℕ) (ha : topRate < a) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ k X : ℕ, (X:ℝ)/size m a k ≤ u →
      ((starts (block m K a X)).card:ℝ) ≤ C*scale m a k := by
  obtain ⟨C,hC,h⟩ := inverse_upper m K ha
  have hu' := unit_pos m
  refine ⟨C*(2*u)^beta a/(unitScale m ^ (topRate/a)),by positivity,fun k X hx => ?_⟩
  have hh : (↑(2*X:ℕ):ℝ) ≤ 2*u*size m a k := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (size_pos ..)).mp hx) (by norm_num)
  refine le_trans (Nat.cast_le.mpr (show (starts (block m K a X)).card ≤
    (block m K a X).card by rw [card_starts]; omega)) ?_
  rw [block_card]
  refine (sub_le_self _ (inverseCount_nonneg ..)).trans ((h _).trans ?_)
  have hr := rpow_le_rpow (by positivity) hh (beta_pos ha).le
  refine (mul_le_mul_of_nonneg_left hr hC.le).trans_eq ?_
  rw [mul_rpow (by positivity) (size_pos ..).le,← size_beta m ha k]
  field_simp


/-- No convergence condition on the residues of 2^k is needed for
a lower bound. All phases in a fixed compact interval share it. -/
theorem positive_frequency (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (ht : 0 < t) (hu : 0 < u) (j : ℕ) (hl : 0 < l) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ X : ℕ,
      t ≤ (X:ℝ)/size m a k → (X:ℝ)/size m a k ≤ u →
      c ≤ frequency (block m K a X) k ((l:ℚ)/2^j) := by
  have hb := pow_pos (base_pos a) j
  obtain ⟨c,hc,h⟩ := patterns hm K ha (mul_pos ht hb) (mul_pos hu hb) l
  obtain ⟨C,hC,hh⟩ := start_upper m K ha (mul_pos hu hb)
  refine ⟨c/C,div_pos hc hC,?_⟩
  filter_upwards [eventually_ge_atTop j,(tendsto_sub_atTop_nat j).eventually h]
    with k hk H X hl' hu'
  have he : (X:ℝ)/size m a (k-j) = X/size m a k * base a^j := by
    have hm' := size_add m a (k-j) j
    rw [Nat.sub_add_cancel hk] at hm'
    rw [hm',← div_div,div_mul_cancel₀ _ hb.ne']
  have h₁ : t*base a^j ≤ (X:ℝ)/size m a (k-j) :=
    he.symm ▸ mul_le_mul_of_nonneg_right hl' hb.le
  have h₂ : (X:ℝ)/size m a (k-j) ≤ u*base a^j :=
    he.symm ▸ mul_le_mul_of_nonneg_right hu' hb.le
  have hg := gap_card m K a X (k-j) j hl
  rw [Nat.sub_add_cancel hk] at hg
  let S := starts (block m K a X)
  have h₃ := H X h₁ h₂ (ends l)
  have h₄ : 0 < (S.card:ℝ) := (mul_pos hc (scale_pos ..)).trans_le
    (h₃.trans (Nat.cast_le.mpr (hg.trans (card_le_card (filter_subset ..)))))
  have h₅ := hh _ _ h₂
  rw [frequency,div_le_div_iff₀ hC h₄]
  refine (mul_le_mul_of_nonneg_left h₅ hc.le).trans ?_
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_right (h₃.trans (Nat.cast_le.mpr hg)) hC.le


variable {X k : ℕ → ℕ} {p : ℚ → ℝ}

theorem positive_on_phase (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t))
    (j : ℕ) (hl : 0 < l) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ frequency (block m K a (X n)) (k n) ((l:ℚ)/2^j) := by
  obtain ⟨c,hc,he⟩ := positive_frequency hm K ha (half_pos ht) (add_pos ht ht) j hl
  refine ⟨c,hc,?_⟩
  filter_upwards [hk.eventually he,h.eventually (lt_mem_nhds (half_lt_self ht)),
    h.eventually (gt_mem_nhds (lt_add_of_pos_right t ht))] with n hn h₁ h₂
  exact hn _ h₁.le h₂.le

/-- Precisely the positive dyadic rationals carry atoms in grid units. -/
theorem atoms_iff (hm : 0 < m) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t))
    (hp : AtomicLimit (block m K a) (topRate/a) X k u p) (d : ℚ) :
    0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j := by
  refine ⟨fun h => hp.support d h.ne',?_⟩
  rintro ⟨j,l,hl,rfl⟩
  obtain ⟨c,hc,he⟩ := positive_on_phase hm K ha hk ht h j hl
  exact hc.trans_le (ge_of_tendsto (hp.pointwise _) he)

/-- Averaging the empirical laws does not lose any of these atoms. -/
theorem mean_atoms_iff (hm : 0 < m) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t))
    (hp : MeanLimit (block m K a) (topRate/a) X k u p) (d : ℚ) :
    0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j := by
  refine ⟨fun h => hp.support d h.ne',?_⟩
  rintro ⟨j,l,hl,rfl⟩
  obtain ⟨c,hc,he⟩ := positive_on_phase hm K ha hk ht h j hl
  exact hc.trans_le (Moving.cesaro_le (Moving.cesaro_of_limit tendsto_const_nhds)
    (hp.pointwise _) he)


/-- Under stable odd residues, every positive dyadic occurs in the
limit and the grid frequencies converge in total variation. -/
theorem geometric_gap_atoms (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hres : StablePowers k) (ht : 0 < t) :
    ∃ p, AtomicLimit (block m K a) (topRate/a) (fun n => ⌊t * base a ^ k n⌋₊)
      k (t ^ (topRate/a))⁻¹ p ∧ ∀ d, 0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j := by
  obtain ⟨p,hp⟩ := geometric_gap_law hm K ha hk hres ht
  exact ⟨p,hp,atoms_iff hm ha hk (div_pos ht (unit_pos m)) (floor_phase m ha hk ht) hp⟩

/-- The Cesàro law of the geometric windows has exactly the same
set of atoms as each fixed factorial offset. -/
theorem geometric_mean_atoms (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    ∃ p, MeanLimit (block m K a) (topRate/a)
      (fun k : ℕ => ⌊t * base a ^ k⌋₊) id (t ^ (topRate/a))⁻¹ p ∧
      ∀ d, 0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j := by
  obtain ⟨p,hp⟩ := geometric_mean_law hm K ha ht
  exact ⟨p,hp,mean_atoms_iff hm ha tendsto_id (div_pos ht (unit_pos m))
    (floor_phase m ha tendsto_id ht) hp⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
