module

public import NumberTheory.Distribution.DyadicPatterns.Abundance
public import NumberTheory.Distribution.DyadicGaps.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact patterns on a finite set of integers

Each occurrence has an anchor, a grid of possible offsets and the
requirement that no other points lie in the full interval. A single
erroneous point can spoil at most one of the chosen intervals.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


open scoped Classical

variable {s : Finset ℕ} {l j k x y A B z : ℕ} {f : ℕ → Bool}

def Holds (s : Finset ℕ) (l k : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  ∀ v ∈ grid l k, 2^k*x+v ∈ s ↔ mark f k v = true

def samples (s : Finset ℕ) (l k A B : ℕ) (f : ℕ → Bool) :=
  (Ioc A B).filter fun x => x ≡ 1 [MOD 2^(l+2)] ∧ Holds s l k f x

theorem mem_samples : x ∈ samples s l k A B f ↔
    x ∈ Ioc A B ∧ x ≡ 1 [MOD 2^(l+2)] ∧ Holds s l k f x := mem_filter

theorem separated (hx : x ≡ 1 [MOD 2^(l+2)]) (hy : y ≡ 1 [MOD 2^(l+2)])
    (h : x < y) : x+l < y := by
  have he := hy.trans hx.symm
  have hl : 2^(l+2) ≤ y-x := by
    exact le_of_not_gt (fun h' => h.not_ge (he.le_of_lt_add (by omega)))
  have := Nat.lt_two_pow_self (n := l+2)
  omega

def segment (l k x : ℕ) := Icc (2^k*x) (2^k*(x+l))

theorem unique_anchor (hx : x ≡ 1 [MOD 2^(l+2)]) (hy : y ≡ 1 [MOD 2^(l+2)])
    (hz : z ∈ segment l k x) (hz' : z ∈ segment l k y) : x = y := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hz'
  have hxy := Nat.le_of_mul_le_mul_left (h₃.trans h₂) (by positivity)
  have hyx := Nat.le_of_mul_le_mul_left (h₁.trans h₄) (by positivity)
  exact le_antisymm (le_of_not_gt fun e => (separated hy hx e).not_ge hyx)
    (le_of_not_gt fun e => (separated hx hy e).not_ge hxy)

/-- Deleting an arbitrary set of bad points costs at most its size. -/
theorem charge {E U : Finset ℕ}
    (hU : ∀ x ∈ U, x ∈ Ioc A B ∧ x ≡ 1 [MOD 2^(l+2)])
    (h : ∀ x ∈ U, (∀ z ∈ segment l k x, z ∉ E) → Holds s l k f x) :
    U.card ≤ (samples s l k A B f).card + E.card := by
  let V := samples s l k A B f
  have he (x) (hx : x ∈ U \ V) : ∃ z, z ∈ segment l k x ∧ z ∈ E := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    obtain ⟨h₁,h₂⟩ := hU x hu
    by_contra! hn
    exact hv (mem_samples.mpr ⟨h₁,h₂,h x hu hn⟩)
  choose! g hg using he
  have hc : (U \ V).card ≤ E.card := by
    apply card_le_card_of_injOn g (fun x hx => (hg x hx).2)
    intro x hx y hy hxy
    exact unique_anchor (hU _ (mem_sdiff.mp hx).1).2 (hU _ (mem_sdiff.mp hy).1).2
      (hg x hx).1 (hxy.symm ▸ (hg y hy).1)
  have := (card_le_card (show U ⊆ V ∪ (U \ V) by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨hx,h⟩))).trans (card_union_le ..)
  exact this.trans (Nat.add_le_add_left hc _)

/-- Once a grid is correct, only points off that grid can spoil the
pattern at full resolution. -/
theorem of_grid (hj : j ≤ k)
    (hh : ∀ v ∈ grid l j, 2^(k-j)*(2^j*x+v) ∈ s ↔ mark f j v = true)
    (ho : ∀ z ∈ segment l k x, z ∉ DyadicGaps.offGrid s (2^(k-j))) :
    Holds s l k f x := by
  intro v hv
  have hq : 2^k = 2^(k-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  by_cases hd : 2^(k-j) ∣ v
  · obtain ⟨w,rfl⟩ := hd
    have hw : w ∈ grid l j := by
      rw [mem_grid,hq,mul_left_comm] at hv
      exact mem_grid.mpr (Nat.le_of_mul_le_mul_left hv (by positivity))
    rw [mark_lift f hj,← hh _ hw,hq,mul_add,← mul_assoc]
  have he : ¬ 2^k ∣ v := fun h => hd ((Nat.pow_dvd_pow _ (Nat.sub_le ..)).trans h)
  have hz : 2^k*x+v ∈ segment l k x := by
    rw [segment,mem_Icc,mul_add,mul_comm _ l]
    exact ⟨by omega,Nat.add_le_add_left (mem_grid.mp hv) _⟩
  have hd' : ¬2^(k-j) ∣ 2^k*x+v := by
    rwa [← Nat.dvd_add_iff_right ((Nat.pow_dvd_pow 2 (Nat.sub_le k j)).mul_right x)]
  simp only [mark,ite_eq_right he,Bool.false_eq_true,iff_false]
  exact fun h => ho _ hz (mem_filter.mpr ⟨h,hd'⟩)


/-- The loss in a periodic lower bound is at most one period. -/
theorem periodic_lower {P : ℕ} {δ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (g : ℕ → Prop) (hg : ∀ {x y}, x ≡ y [MOD P] → (g x ↔ g y))
    (hm : δ ≤ avg P (fun x => bit (g x))) (A B : ℕ) :
    ((↑(B-A:ℕ):ℝ)-P)*δ ≤ ((Ioc A B).filter g).card := by
  let b := (B-A)/P
  have hh (z : ℕ) : (P:ℝ)*δ ≤ ∑ x ∈ range P, bit (g (z+x)) := by
    have h := avg_translate (f := fun x => bit (g x)) hP
      (fun h => congrArg bit (propext (hg h))) z
    rw [← h,avg,le_div_iff₀ (by positivity),mul_comm δ] at hm
    simpa only [add_comm z] using hm
  have he : (P:ℝ)*(b:ℝ)*δ ≤ ∑ x ∈ range (P*b), bit (g (A+1+x)) := by
    rw [blocks]
    have h := sum_le_sum (s := range b) (fun j _ => hh (A+1+P*j))
    simpa only [sum_const,nsmul_eq_mul,card_range,add_assoc,add_comm,add_left_comm,
      mul_assoc,mul_left_comm,mul_comm] using h
  have h₀ : B-A ≤ P*b+P := by
    have := Nat.mod_lt (B-A) hP
    have := Nat.mod_add_div (B-A) P
    unfold b
    omega
  have h₁ : (↑(B-A:ℕ):ℝ) ≤ (P:ℝ)*b+P := by exact_mod_cast h₀
  rw [← sum_boole (R := ℝ),← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range,
    Nat.add_sub_add_right]
  refine (mul_le_mul_of_nonneg_right (by linarith : (↑(B-A:ℕ):ℝ)-P ≤ P*(b:ℝ)) hδ.le).trans
    (he.trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_div_le _ _))
    (fun _ _ _ => bit_nonneg _)

end NumberTheory.Distribution.DyadicPatterns
