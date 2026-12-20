module

public import NumberTheory.Counting.PowerNeighbours.Cubes
public import NumberTheory.Counting.PowerNeighbours.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting neighbours up to a fourth power
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {K q j x X D : ℕ}

def higher (K : ℕ) (s : Bool) := (Icc 1 K).biUnion fun q =>
  (range (Nat.log 2 (K^4)+1)).image fun j => top s (q^j)

def reducible (K : ℕ) :=
  (splitBases K).image (·^2) ∪ (splitBases K).image (·^3) ∪
    (splitBases K).image (fun q => q^3+1)

def pell (K : ℕ) := (Icc 1 K).biUnion fun r =>
  (factors true (K^2) r).image fun k => r*k^2

def counts (K : ℕ) := higher K false ∪ higher K true ∪ reducible K ∪ pell K ∪
  ((middle K ∪ largeCubes K).image fun q => q^2+1)

private theorem square_mem (hq : 1 < q) (hk : q ≤ K^2) (hu : q^2 + 1 ≤ K^4)
    (hr : radical (q^2+1) < q) : q^2+1 ∈ counts K := by
  rcases layers hr rfl K with ⟨r,k,ha,hb,hc,hd,he⟩|⟨m,hm,hd,h₁,h₂⟩|ht
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
      (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨ha,hb⟩,mem_image.mpr
        ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hc,hd.trans hk⟩,q,hd,he⟩,he.symm⟩⟩))))
  · have hmx := (Nat.le_of_dvd (by positivity) hd).trans hu
    have hq' : q ∈ middle K := mem_biUnion.mpr
      ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hmx⟩,h₁,h₂⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hk⟩,hd⟩⟩
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨q,mem_union.mpr (Or.inl hq'),rfl⟩))
  have hq' : q ∈ largeCubes K := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hk⟩,hu,ht⟩
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨q,mem_union.mpr (Or.inr hq'),rfl⟩))

private theorem higher_mem (hq : 1 < q) (hj : 4 ≤ j) (hu : q^j ≤ K^4)
    (hs : x+1 = q^j ∨ q^j+1 = x) : max x (q^j) ∈ higher K false ∪ higher K true := by
  have hk : q ≤ K :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by omega)
      ((Nat.pow_le_pow_right (by omega) hj).trans hu)
  have hq' : q ∈ Icc 1 K := mem_Icc.mpr ⟨by omega,hk⟩
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hq j).trans hu)
  have hj' : j ∈ range (Nat.log 2 (K^4)+1) := mem_range.mpr (Nat.lt_succ_of_le he)
  have hh (s) : top s (q^j) ∈ higher K s := mem_biUnion.mpr
    ⟨q,hq',mem_image.mpr ⟨j,hj',rfl⟩⟩
  rw [mem_union]
  rcases hs with hs|hs
  · left; simpa [top,← hs] using hh false
  right; simpa [top,← hs] using hh true

theorem cover_fourth (hX : X ≤ K^4) : candidates X ⊆ counts K := by
  intro c hc
  obtain ⟨hn,q,j,x,hq,hj,hx,hr,hs,rfl⟩ := mem_filter.mp hc
  obtain ⟨hu,hv⟩ := max_le_iff.mp ((mem_Icc.mp hn).2.trans hX)
  have hk : q ≤ K^2 := by
    have hh := (Nat.pow_le_pow_right (show 0 < q by omega) hj).trans hv
    by_contra! hn
    nlinarith only [hh,Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)]
  have hl (he : x+1 = q^2 ∨ x+1 = q^3 ∨ q^3+1 = x)
      (h : max x (q^j) = q^2 ∨ max x (q^j) = q^3 ∨ max x (q^j) = q^3+1) :
      max x (q^j) ∈ counts K := by
    have hb := split_mem hq hk hx hu hr he
    apply mem_union.mpr
    left
    apply mem_union.mpr
    left
    apply mem_union.mpr
    right
    simp only [reducible,mem_union]
    rcases h with h|h|h
    · exact Or.inl (Or.inl (mem_image.mpr ⟨q,hb,h.symm⟩))
    · exact Or.inl (Or.inr (mem_image.mpr ⟨q,hb,h.symm⟩))
    exact Or.inr (mem_image.mpr ⟨q,hb,h.symm⟩)
  rcases eq_or_lt_of_le hj with rfl|hj
  · rcases hs with rfl|he
    · rw [max_eq_left (by omega)]
      exact square_mem hq hk hu hr
    exact hl (Or.inl he) (Or.inl (by omega))
  rcases eq_or_lt_of_le (show 3 ≤ j from hj) with rfl|hj
  · exact hl (Or.inr hs.symm) (by omega)
  exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
    (mem_union.mpr (Or.inl (higher_mem hq hj hv hs.symm))))))


private theorem log_bound (hK : 0 < K)
    (hD : ∀ n : ℕ, 0 < n → n ≤ K^4 → n.divisors.card ≤ D) :
    Nat.log 2 (K^4)+1 ≤ D := by
  have ht := hD (2^Nat.log 2 (K^4)) (by positivity)
    (Nat.pow_log_le_self 2 (by positivity))
  rwa [Nat.divisors_prime_pow Nat.prime_two,card_map,card_range] at ht

private theorem easy_bound (hK : 0 < K)
    (hD : ∀ n : ℕ, 0 < n → n ≤ K^4 → n.divisors.card ≤ D) :
    (counts K).card ≤ 3*K*D + 12*(small K).card + (middle K).card + 72*K := by
  have ht := log_bound hK hD
  have hh (s) : (higher K s).card ≤ K*D := by
    exact (card_biUnion_le_card_mul _ _ D (fun _ _ =>
      card_image_le.trans (by rwa [card_range]))).trans (by simp)
  have hp : (pell K).card ≤ K*D := by
    refine (card_biUnion_le_card_mul _ _ D (fun r _ =>
      card_image_le.trans ((factors_bound true (K^2) r).trans ?_))).trans (by simp)
    exact (Nat.add_le_add_right (Nat.log_mono_right
      (Nat.pow_le_pow_right hK (by decide : 2 ≤ 4))) 1).trans ht
  have hr : (reducible K).card ≤ 12*(small K).card := by
    unfold reducible
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (card_union_le ..) card_image_le).trans
    apply (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) le_rfl).trans
    have := split_bound K
    omega
  unfold counts
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) (card_image_le.trans (card_union_le ..))).trans
  apply (Nat.add_le_add (Nat.add_le_add (card_union_le ..) hp)
    (Nat.add_le_add le_rfl (largeCubes_bound hK))).trans
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (card_union_le ..) hr) le_rfl) le_rfl).trans
  nlinarith only [hh true,hh false]

/-- Two subpower costs control all cases. D bounds the divisor function
through K⁴. The mass is the sum of reciprocal radicals up to that point. -/
theorem fourth_bound (hK : 0 < K) (hx : X ≤ K^4)
    (hD : ∀ n : ℕ, 0 < n → n ≤ K^4 → n.divisors.card ≤ D) :
    ((candidates X).card:ℝ) ≤ 120*K*D*(mass K+1) := by
  have hb := (card_le_card (cover_fourth hx)).trans (easy_bound hK hD)
  have ht : 1 ≤ (D:ℝ) := by
    exact_mod_cast (show 1 ≤ D by have := log_bound hK hD; omega)
  have hp : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hm := mass_nonneg K
  apply (Nat.cast_le.mpr hb).trans
  push_cast
  nlinarith only [middle_bound hK hD,small_bound K,mul_le_mul_of_nonneg_left ht hp,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hp hm),mul_nonneg hp hm,hp]

end NumberTheory.Counting.PowerNeighbours
