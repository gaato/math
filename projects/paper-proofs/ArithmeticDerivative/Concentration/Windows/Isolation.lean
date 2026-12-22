module

public import ArithmeticDerivative.Concentration.Windows.Blocks
public import NumberTheory.Distribution.DyadicGaps.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both tails of the distance to a nearest successful index

Spacings much shorter than X^θ involve a point of low two-adic
valuation. A second moment makes their proportion small. In the
other direction isolated points use disjoint intervals.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Finset Filter Topology Real Phase NumberTheory.Distribution.DyadicGaps
open Classical

variable {m K X i j q h : ℕ} {a : ℝ}

/-- Members with at least one *other* member at distance at most h. -/
def near (s : Finset ℕ) (h : ℕ) :=
  s.filter fun i => ∃ j ∈ s, i ≠ j ∧ i ≤ j+h ∧ j ≤ i+h

def isolated (s : Finset ℕ) (h : ℕ) := s \ near s h

private theorem unique_multiple (hi : q ∣ i) (hj : q ∣ j)
    (h₁ : i < j+q) (h₂ : j < i+q) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < j-i) (Nat.dvd_sub hj hi)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0 < i-j) (Nat.dvd_sub hi hj)
  omega

private theorem charge (s : Finset ℕ) (hq : 2*h < q) :
    (near s h).card ≤ 2 * (s.filter fun n => ¬q ∣ n).card := by
  let S := (near s h).filter fun n => q ∣ n
  let T := s.filter fun n => ¬q ∣ n
  have hi (i : ℕ) (hi : i ∈ S) : ∃ j ∈ T, i ≤ j+h ∧ j ≤ i+h := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨_,j,hj,he,hl,hu⟩ := mem_filter.mp h₁
    refine ⟨j,mem_filter.mpr ⟨hj,fun hd => ?_⟩,hl,hu⟩
    exact he (unique_multiple h₂ hd (by omega) (by omega))
  choose! f hf using hi
  have hu : S.card ≤ T.card := by
    apply card_le_card_of_injOn f (fun i h => (hf i h).1)
    intro i hi j hj he
    obtain ⟨_,hi₁,hi₂⟩ := hf i hi
    obtain ⟨_,hj₁,hj₂⟩ := hf j hj
    exact unique_multiple (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by omega) (by omega)
  rw [← card_filter_add_card_filter_not (s := near s h) (fun n => q ∣ n),two_mul]
  exact Nat.add_le_add hu (card_le_card (fun i h =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩))

/-- The number of successes that are not multiples of 2^r.
The constant is independent of all the collision parameters. -/
theorem off_grid :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ) (a : ℝ), topRate ≤ a →
      ∀ X r : ℕ, ((offGrid (block m K a X) (2^r)).card:ℝ) * ((X:ℝ)^(topRate/a))^2 ≤
        C * 2^r * X := by
  obtain ⟨C,hC,h⟩ := low_moment
  refine ⟨2*C*(2*exp 1)^2,by positivity,fun m K a ha X r => ?_⟩
  rcases eq_or_ne X 0 with rfl|hx
  · simp [offGrid,block]
  let s := block m K a X
  let T := (X:ℝ)^(topRate/a)/(2*exp 1)
  let f := fun n => ¬2^r ∣ n
  have hi (i : ℕ) (h' : i ∈ s.filter f) : T ≤ slopeWeight i := by
    obtain ⟨⟨hi,_⟩,hs⟩ := mem_block.mp (mem_filter.mp h').1
    exact hs.block_weight ha (by omega) (by omega)
  have hs : ((s.filter f).card:ℝ)*T^2 ≤ C*2^r*(↑(2*X:ℕ):ℝ) := by
    apply le_trans _ (h (2*X) r)
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s := s.filter f) (fun i hi' =>
      pow_le_pow_left₀ (by unfold T; positivity) (hi i hi') 2)).trans ?_
    unfold low
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
    intro i hi'
    obtain ⟨hm,hf⟩ := mem_filter.mp hi'
    have := (mem_block.mp hm).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,this.2⟩,hf⟩
  unfold T at hs
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat] at hs
  exact hs.trans_eq (by ring)

/-- An absolute estimate valid at every cutoff, with no restriction on
the modulus. The factor X^(2θ) is on the left to avoid division by zero. -/
theorem near_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ) (a : ℝ), topRate ≤ a →
      ∀ X h : ℕ, ((near (block m K a X) h).card:ℝ) * ((X:ℝ)^(topRate/a))^2 ≤ C*h*X := by
  obtain ⟨C,hC,h⟩ := off_grid
  refine ⟨8*C,by positivity,fun m K a ha X h' => ?_⟩
  rcases eq_or_ne X 0 with rfl|hx
  · simp [near,block]
  rcases eq_or_ne h' 0 with rfl|hh
  · have h₀ : near (block m K a X) 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨_,j,_,hne,hl,hu⟩ := mem_filter.mp hi
      omega
    simp [h₀]
  let r := (Nat.log 2 (2*h')).succ
  let s := block m K a X
  have hl : 2*h' < 2^r := Nat.lt_pow_succ_log_self (by decide) _
  have hu : (2:ℝ)^r ≤ 4*h' := by
    have hh := Nat.pow_log_le_self 2 (by omega : 2*h' ≠ 0)
    have he : 2^r ≤ 4*h' := by unfold r; rw [pow_succ]; omega
    exact_mod_cast he
  have h₁ : ((near s h').card:ℝ) ≤ 2*((offGrid s (2^r)).card:ℝ) := by
    exact_mod_cast charge s hl
  have h₂ := mul_le_mul_of_nonneg_right hu (show 0 ≤ C*(X:ℝ) by positivity)
  have h₃ : ((offGrid s (2^r)).card:ℝ) * ((X:ℝ)^(topRate/a))^2 ≤ C * 2^r * X :=
    h m K a ha X r
  change ((near s h').card:ℝ) * ((X:ℝ)^(topRate/a))^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((X:ℝ)^(topRate/a))),h₃,h₂]

theorem isolated_bound {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ 2*X) (hh : 0 < h) :
    (isolated s h).card ≤ 2*X/h + 1 := by
  apply le_trans _ (far_bound hs hh)
  apply card_le_card
  intro i hi
  obtain ⟨hi,h₁⟩ := mem_sdiff.mp hi
  refine mem_filter.mpr ⟨hi,fun j hj hij => ?_⟩
  by_contra! h'
  exact h₁ (mem_filter.mpr ⟨hi,j,hj,hij.ne,by omega,h'⟩)

end ArithmeticDerivative.Collision.Ordinary.Windows
