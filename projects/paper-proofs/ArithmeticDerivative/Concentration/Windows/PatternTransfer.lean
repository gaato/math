module

public import ArithmeticDerivative.Concentration.Windows.Matching
public import ArithmeticDerivative.Concentration.Windows.PhaseLimits
public import NumberTheory.Distribution.DyadicPatterns.Samples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a finite table to an exact success pattern

Only mismatches on the chosen grid and extra successes off the grid
can spoil a pattern far from its thresholds. Distinct anchors produce
disjoint intervals, so each such error spoils at most one sample.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open DyadicPatterns (Matches mark Holds samples segment)
variable {l m K k j R X i x : ℕ} {t u a T δ : ℝ}

/-- Aligned occurrences in the dyadic window, with disjoint test
intervals. The offsets are 0 through l in units of 2^k. -/
def occurrences (m K : ℕ) (a : ℝ) (X k l : ℕ) (f : ℕ → Bool) :=
  samples (block m K a X) l k (X/2^k) (2*(X/2^k)-l) f

private theorem inside (hj : j ≤ k) (hx : x ∈ Ioc (X/2^k) (2*(X/2^k)-l))
    (hi : i ∈ DyadicPatterns.grid l j) :
    let n := 2^(k-j)*(2^j*x+i)
    n ∈ segment l k x ∧ X < n ∧ n ≤ 2*X := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
  have hlo := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp h₁
  have hu : x+l ≤ 2*(X/2^k) := by omega
  have hhi : (x+l)*2^k ≤ 2*X := (Nat.mul_le_mul_right (2^k) hu).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X (2^k)))
  rw [DyadicPatterns.segment,mem_Icc,mul_add,← mul_assoc,← pow_add,Nat.sub_add_cancel hj,mul_add,
    mul_comm (2^k) x,mul_comm (2^k) l]
  rw [add_mul] at hhi
  have := DyadicPatterns.scaled (DyadicPatterns.mem_grid.mp hi) hj
  omega

private theorem scaled_bounds (hj : j ≤ k)
    (ht : t ≤ X / size m a k) (ht' : X / size m a k ≤ u)
    (hl : X < 2^(k-j)*i) (hu : 2^(k-j)*i ≤ 2*X) :
    t * meshScale m a j k < i ∧ (i:ℝ) ≤ 2*u * meshScale m a j k := by
  have h₁ := (le_div_iff₀ (size_pos ..)).mp ht
  have h₂ := (div_le_iff₀ (size_pos ..)).mp ht'
  have he : size m a k = (2:ℝ)^(k-j)*meshScale m a j k := by
    rw [size,meshScale,← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  rw [he] at h₁ h₂
  have h₃ : (X:ℝ) < 2^(k-j)*(i:ℝ) := by exact_mod_cast hl
  have h₄ : (2:ℝ)^(k-j)*i ≤ 2*X := by exact_mod_cast hu
  have hp : 0 < (2:ℝ)^(k-j) := by positivity
  constructor
  · apply (mul_lt_mul_iff_right₀ hp).mp
    linarith only [h₁,h₃]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₂,h₄]

private theorem separate_thresholds (ha : topRate < a)
    (hl : -(log 4 * gamma a)*T < log t) (hu : log (2*u) < log 4 * gamma a*T)
    (ht : 0 < t) (hu' : 0 < u) (hz : t < (i:ℝ)/meshScale m a j k)
    (hz' : (i:ℝ)/meshScale m a j k ≤ 2*u)
    (b : Bool) (h : if b then T ≤ DyadicPatterns.table (beta a) (PrimeArcs.odds (R+1))
      (fun p => Nat.log p R) R j (2^k) i else
      DyadicPatterns.table (beta a) (PrimeArcs.odds (R+1)) (fun p => Nat.log p R) R j (2^k) i ≤ -T) :
    (i:ℝ) ≤ weight a R j (2^k) i * meshScale m a j k ↔ b = true := by
  have hc := mul_pos log_four_pos (zero_lt_one.trans (gamma_gt ha))
  rw [← div_le_iff₀ (meshScale_pos ..),weight]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,iff_true,iff_false] at h ⊢
  · apply not_le.mpr
    apply lt_trans _ hz
    rw [← lt_log_iff_exp_lt ht]
    exact (mul_le_mul_of_nonneg_left h hc.le).trans_lt (by rwa [mul_neg,← neg_mul])
  apply le_trans hz'
  rw [← log_le_iff_le_exp (by positivity : 0 < 2*u)]
  exact hu.le.trans (mul_le_mul_of_nonneg_left h hc.le)


def errors (m K : ℕ) (a u : ℝ) (R j k : ℕ) :=
  (Ioc 0 ⌊2*u*meshScale m a j k⌋₊).filter fun i => mismatch m K a R j k (2^k) i = 1

theorem errors_le (m K : ℕ) (a u : ℝ) (R j k : ℕ) :
    ((errors m K a u R j k).card:ℝ) ≤
      ∑ i ∈ Ioc 0 ⌊2*u*meshScale m a j k⌋₊, mismatch m K a R j k (2^k) i := by
  rw [errors,← sum_boole]
  apply sum_le_sum
  intro i _
  split
  · exact le_of_eq (by symm; assumption)
  exact abs_nonneg _

theorem no_error (h : i ∉ errors m K a u R j k)
    (hl : 0 < (i:ℝ)) (hu : (i:ℝ) ≤ 2*u*meshScale m a j k) :
    success m K a (2^(k-j)*i) ↔ (i:ℝ) ≤ weight a R j (2^k) i * meshScale m a j k := by
  have hn : mismatch m K a R j k (2^k) i ≠ 1 := fun he =>
    h (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.cast_pos.mp hl,Nat.le_floor hu⟩,he⟩)
  unfold mismatch at hn
  generalize success m K a (2^(k-j)*i) = P, ((i:ℝ) ≤ weight a R j (2^k) i * meshScale m a j k) = Q at hn ⊢
  by_cases hp : P <;> by_cases hq : Q <;> simp [bit,hp,hq] at hn ⊢

private theorem one_row (ha : topRate < a) (ht : 0 < t) (hu' : 0 < u)
    (hl : -(log 4 * gamma a)*T < log t) (hu : log (2*u) < log 4 * gamma a*T)
    (hj : j ≤ k) (h₁ : t ≤ X / size m a k) (h₂ : X / size m a k ≤ u)
    (f : ℕ → Bool) (hx : x ∈ Ioc (X/2^k) (2*(X/2^k)-l))
    (hm : Matches l j f T (DyadicPatterns.table (beta a) (PrimeArcs.odds (R+1))
      (fun p => Nat.log p R) R j (2^k)) (2^j*x))
    (he : ∀ z ∈ segment l k x, z ∉ offGrid (block m K a X) (2^(k-j)) ∪
      (errors m K a u R j k).image (2^(k-j)*·)) :
    Holds (block m K a X) l k f x := by
  refine DyadicPatterns.of_grid hj ?_ (fun z hz h => he z hz (mem_union_left _ h))
  intro i hi
  obtain ⟨hs,hx₁,hx₂⟩ := inside hj hx hi
  obtain ⟨hz,hz'⟩ := scaled_bounds hj h₁ h₂ hx₁ hx₂
  have hn : 2^j*x+i ∉ errors m K a u R j k := fun h =>
    he _ hs (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))
  rw [mem_block,and_iff_right ⟨hx₁,hx₂⟩]
  exact (no_error hn ((mul_pos ht (meshScale_pos ..)).trans hz) hz').trans
    (separate_thresholds ha hl hu ht hu' ((lt_div_iff₀ (meshScale_pos ..)).mpr hz)
      ((div_le_iff₀ (meshScale_pos ..)).mpr hz') _ (hm i hi))


/-- A deterministic lower bound with the periodic, grid and off-grid
errors kept separate. -/
theorem pattern_bound (ha : topRate < a) (ht : 0 < t) (hu' : 0 < u)
    (hl : -(log 4 * gamma a)*T < log t) (hu : log (2*u) < log 4 * gamma a*T)
    (hj : j ≤ k) (h₁ : t ≤ X / size m a k) (h₂ : X / size m a k ≤ u)
    (hR : l+2 ≤ R) (f : ℕ → Bool) (hδ : 0 < δ)
    (hd : δ ≤ DyadicPatterns.density (PrimeArcs.odds (R+1)) (fun p => Nat.log p R)
      R j l k f T (beta a)) (K : ℕ) :
    ((↑(X/2^k:ℕ):ℝ) - l - PrimeArcs.Pair.modulus R (PrimeArcs.odds (R+1))) * δ ≤
      (occurrences m K a X k l f).card + ((offGrid (block m K a X) (2^(k-j))).card:ℝ) +
      ∑ i ∈ Ioc 0 ⌊2*u*meshScale m a j k⌋₊, mismatch m K a R j k (2^k) i := by
  let P := PrimeArcs.Pair.modulus R (PrimeArcs.odds (R+1))
  let A := X/2^k
  let B := 2*A-l
  let g (x : ℕ) := x ≡ 1 [MOD 2^(l+2)] ∧
    Matches l j f T (DyadicPatterns.table (beta a) (PrimeArcs.odds (R+1))
      (fun p => Nat.log p R) R j (2^k)) (2^j*x)
  have hg {i b} (h : i ≡ b [MOD P]) : g i ↔ g b :=
    DyadicPatterns.matches_mod (fun p _ => Nat.log_le_self p R) hR j k f h
  have hp : 0 < P := PrimeArcs.Pair.pos _ (fun _ h => (PrimeArcs.odds_iff.mp h).1)
  have h := DyadicPatterns.periodic_lower hp hδ g hg hd A B
  let U := (Ioc A B).filter g
  have hh := DyadicPatterns.charge (U := U) (A := A) (B := B)
    (fun _ hx => ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
    (fun x hx => one_row (R := R) (K := K) ha ht hu' hl hu hj h₁ h₂ f
      (mem_filter.mp hx).1 (mem_filter.mp hx).2.2)
  have hb : (A:ℝ) ≤ (↑(B-A:ℕ):ℝ) + l := by
    exact_mod_cast (show A ≤ B-A+l by unfold B; omega)
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (A:ℝ)-l-P ≤
    (↑(B-A:ℕ):ℝ)-P) hδ.le) (h.trans ?_)
  have hh' := hh.trans (Nat.add_le_add_left (le_trans (card_union_le ..)
    (Nat.add_le_add_left card_image_le _)) _)
  have he := (Nat.cast_le (α := ℝ)).mpr hh'
  simp only [Nat.cast_add,← add_assoc] at he
  convert he.trans (add_le_add le_rfl (errors_le m K a u R j k)) using 1
  · congr 2
    ext
    simp [U]
  rfl

end ArithmeticDerivative.Collision.Ordinary.Windows
