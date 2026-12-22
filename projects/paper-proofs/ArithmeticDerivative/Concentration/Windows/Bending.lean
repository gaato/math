module

public import ArithmeticDerivative.Concentration.Windows.Nesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous second-difference estimate for all gap counts
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


variable {m K k : ℕ} {a r s t ε : ℝ}

def bend (f : ℝ → ℝ) (r s t : ℝ) := 2*f s - f r - f t

private theorem split_slice (m K : ℕ) (a : ℝ) (k : ℕ) (hrs : r ≤ s) :
    slice m K a k 0 s = slice m K a k 0 r ∪ slice m K a k r s ∧
      ∀ i ∈ slice m K a k 0 r, ∀ l ∈ slice m K a k r s, i < l := by
  have h : limitX m a k r ≤ limitX m a k s :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hrs (size_pos ..).le)
  simp only [slice,limitX,zero_mul,Nat.floor_zero] at *
  constructor
  · ext i
    simp only [mem_union,mem_filter,mem_Ioc]
    by_cases hi : i ≤ ⌊r * size m a k⌋₊
    · exact ⟨fun H => .inl ⟨⟨H.1.1,hi⟩,H.2⟩,fun H => H.elim
        (fun h' => ⟨⟨h'.1.1,h'.1.2.trans h⟩,h'.2⟩) fun h' => (hi.not_gt h'.1.1).elim⟩
    have hp := lt_of_not_ge hi
    exact ⟨fun H => .inr ⟨⟨hp,H.1.2⟩,H.2⟩,fun H => H.elim
      (fun h' => (hi h'.1.2).elim) fun h' => ⟨⟨by omega,h'.1.2⟩,h'.2⟩⟩
  intro i hi l hl
  exact lt_of_le_of_lt (mem_Ioc.mp (mem_filter.mp hi).1).2 (mem_Ioc.mp (mem_filter.mp hl).1).1

private theorem slice_card (m K : ℕ) (a : ℝ) (k : ℕ) (hrs : r ≤ s) :
    ((slice m K a k r s).card:ℝ) = inverseCount m K a (limitX m a k s) -
      inverseCount m K a (limitX m a k r) := by
  obtain ⟨he,hlt⟩ := split_slice m K a k hrs
  have hd : Disjoint (slice m K a k 0 r) (slice m K a k r s) :=
    disjoint_left.mpr fun i h₁ h₂ => (hlt i h₁ i h₂).false
  have h (u : ℝ) : inverseCount m K a (limitX m a k u) = ((slice m K a k 0 u).card:ℝ) := by
    rw [inverseCount_card,slice,show limitX m a k 0 = 0 by simp [limitX]]
    rfl
  rw [h,h,he,card_union_of_disjoint hd,Nat.cast_add,add_sub_cancel_left]

private def countTo (m K : ℕ) (a : ℝ) (k : ℕ) (P : ℕ → Prop) (t : ℝ) :=
  hits P (slice m K a k 0 t)

private theorem slice_cost (m K : ℕ) (a : ℝ) (k : ℕ) (P : ℕ → Prop) (hrs : r ≤ s) :
    |countTo m K a k P s - (countTo m K a k P r + hits P (slice m K a k r s))| ≤ 1 := by
  obtain ⟨he,hlt⟩ := split_slice m K a k hrs
  rw [countTo,countTo,he]
  exact hits_split _ hlt

private theorem round_cost (m K : ℕ) (a : ℝ) (k : ℕ) (P : ℕ → Prop) (ht : 0 < t) :
    |hits P (block m K a (limitX m a k t)) -
      (countTo m K a k P (2*t) - countTo m K a k P t)| ≤ 3 := by
  let X := limitX m a k t
  let Y := limitX m a k (2*t)
  have h₁ : 2*X ≤ Y := by
    unfold Y limitX
    apply Nat.le_floor
    push_cast
    have h : (X:ℝ) ≤ t*size m a k := Nat.floor_le (mul_pos ht (size_pos ..)).le
    linarith
  have h₂ : Y ≤ 2*X+1 := by
    have h : (Y:ℝ) ≤ 2*t*size m a k := Nat.floor_le (mul_pos (by positivity) (size_pos ..)).le
    have h' : t*size m a k < (X:ℝ)+1 := Nat.lt_floor_add_one _
    have h'' : Y < 2*X+2 := by
      rw [← Nat.cast_lt (α := ℝ)]
      push_cast
      linarith
    omega
  have hsub : block m K a X ⊆ slice m K a k t (2*t) := by
    intro n hn
    obtain ⟨⟨hl,hu⟩,hs⟩ := mem_block.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans h₁⟩,hs⟩
  have hd : slice m K a k t (2*t) \ block m K a X ⊆ {Y} := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hv : ¬n ≤ 2*X := fun h => hn' (mem_block.mpr ⟨⟨hl,h⟩,hs⟩)
    change n ≤ Y at hu
    exact mem_singleton.mpr (by omega)
  have hn : ((slice m K a k t (2*t) \ block m K a X).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hd).trans (card_singleton Y).le
  have h := deletion hsub P
  change |hits P _ - hits P _| ≤ _ at h
  have h' := slice_cost m K a k P (by linarith : t ≤ 2*t)
  change |hits P (block m K a X) - _| ≤ _
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

private theorem prefix_bend (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hr : 0 < r) (hrs : r < s) (he : s-r = t-s) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : ℕ → Prop,
      |bend (countTo m K a k P) r s t| ≤
        (2 * bend (whole m K a k) r s t + 4*ε) * scale m a k + 2 := by
  filter_upwards [nesting hm K ha hr hrs he hε] with k hk P
  obtain ⟨v,hv⟩ := hk
  have hst : s ≤ t := by linarith
  have h := hits_le P ((slice m K a k r s).image (· + v)) (slice m K a k s t)
  rw [hits_shift,card_image_of_injective _ (fun i j h => Nat.add_right_cancel h),
    slice_card m K a k hrs.le,slice_card m K a k hst] at h
  have e₁ := slice_cost m K a k P hrs.le
  have e₂ := slice_cost m K a k P hst
  simp only [bend,whole,add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ (scale_pos ..).ne']
  rw [abs_le] at h e₁ e₂ ⊢
  constructor <;> linarith

def sampleHits (m K : ℕ) (a : ℝ) (k : ℕ) (P : ℕ → Prop) (t : ℝ) :=
  hits P (block m K a (limitX m a k t)) / scale m a k

def envelope (f : ℝ → ℝ) (t : ℝ) := 2 * (f t + f (2*t))

theorem sample_bend (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hr : 0 < r) (hrs : r < s) (he : s-r = t-s) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : ℕ → Prop, |bend (sampleHits m K a k P) r s t| ≤
      bend (envelope (whole m K a k)) r s t + ε := by
  have hs := hr.trans hrs
  have ht : 0 < t := by linarith
  have hδ : 0 < ε/16 := by positivity
  filter_upwards [prefix_bend hm K ha hr hrs he hδ,
    prefix_bend hm K ha (by positivity : 0 < 2*r) (by linarith : 2*r < 2*s)
      (by linarith : 2*s-2*r = 2*t-2*s) hδ,
    (scale_top m ha).eventually (eventually_ge_atTop (32/ε))] with k h₁ h₂ h₃ P
  have hl := h₁ P
  have hu := h₂ P
  have er := round_cost m K a k P hr
  have es := round_cost m K a k P hs
  have et := round_cost m K a k P ht
  rw [div_le_iff₀ hε] at h₃
  rw [abs_le] at hl hu er es et ⊢
  simp only [bend,envelope,sampleHits] at hl hu ⊢
  constructor
  · apply (mul_le_mul_iff_left₀ (scale_pos m a k)).mp
    rw [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ (scale_pos ..).ne',
      div_mul_cancel₀ _ (scale_pos ..).ne',div_mul_cancel₀ _ (scale_pos ..).ne']
    linarith only [hl,hu,h₃,er,es,et]
  apply (mul_le_mul_iff_left₀ (scale_pos m a k)).mp
  rw [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ (scale_pos ..).ne',
    div_mul_cancel₀ _ (scale_pos ..).ne',div_mul_cancel₀ _ (scale_pos ..).ne']
  linarith only [hl,hu,h₃,er,es,et]

end ArithmeticDerivative.Collision.Ordinary.Windows
