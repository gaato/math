module

public import NumberTheory.Distribution.PrimeArcs.PairError
public import NumberTheory.Distribution.Moving.Links
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating consecutive gaps to integer pairs

At mesh 2^(-j), a gap of length one takes 2^j steps. Decompose its
starting point into an integer and one of 2^j offsets. At the zero
offset, comparing just the endpoints recovers the integer experiment.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Finset Moving
variable {s : Finset ℕ} {N L j i n : ℕ} {E : ℕ → ℕ} {β T : ℝ}

theorem cap_scale (N j n : ℕ) : cap (N+j) 2 (2^j*n) = j + cap N 2 n := by
  have hh : j+cap N 2 n ≤ N+j := by have := cap_le N 2 n; omega
  have hu : j + cap N 2 n ≤ cap (N+j) 2 (2^j*n) := by
    rw [le_cap hh,pow_add]
    exact Nat.mul_dvd_mul_left _ (cap_dvd ..)
  apply le_antisymm _ hu
  have h := cap_le (N+j) 2 (2^j*n)
  have he : cap (N+j) 2 (2^j*n)-j ≤ N := by omega
  suffices cap (N+j) 2 (2^j*n)-j ≤ cap N 2 n by omega
  rw [le_cap he]
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^j)
  rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ cap (N+j) 2 (2^j*n))]
  exact cap_dvd ..

theorem sum_scale (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p)
    (E : ℕ → ℕ) (j n : ℕ) : cappedSum s E (2^j*n) = cappedSum s E n := by
  refine sum_congr rfl fun p hp => ?_
  have hd : p.Coprime 2 := (Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr
    (by have := (hs p hp).2; omega)
  have he : cap (E p) p (2^j*n) = cap (E p) p n := by
    apply le_antisymm
    · exact (le_cap (cap_le ..)).mpr ((hd.pow _ j).dvd_mul_left.mp (cap_dvd ..))
    exact (le_cap (cap_le ..)).mpr (dvd_mul_of_dvd_right (cap_dvd ..) _)
  rw [he]

theorem value_scale (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (β : ℝ) (E : ℕ → ℕ)
    (N j : ℕ) (u : Bool) (n : ℕ) :
    value β s E N j u (2^j*n) = value β s E N 0 u n := by
  rw [value,value,cap_scale,Nat.cast_add,add_sub_cancel_left,
    show factor u * (2^j*n) + 2^j = 2^j*(factor u*n+1) by ring,
    sum_scale hs,sum_scale hs]
  simp

theorem off_grid (hi : i ∈ Ico 1 (2^j)) (N n : ℕ) :
    cap (N+j) 2 (2^j*n+i) ≤ cap j 2 i := by
  have h : cap (N+j) 2 (2^j*n+i) < j := by
    by_contra! h
    have hd : 2^j ∣ 2^j*n+i := (Nat.pow_dvd_pow _ h).trans (cap_dvd ..)
    have he := (Nat.dvd_add_iff_right (dvd_mul_right _ n)).mpr hd
    exact (mem_Ico.mp hi).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hi).1 he)
  rw [le_cap h.le]
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h.le) n)).mpr
    (cap_dvd ..)

private theorem interior (hβ : 0 ≤ β) (ht : (L:ℝ) ≤ T) (hi : i ∈ Ico 1 (2^j))
    {u : Bool} (h : T ≤ value β s E N j u (2^j*n+i)) :
    (L:ℝ) + depth j i/2 ≤ cappedSum s E (2^j*n+i) := by
  have hd : (cap (N+j) 2 (2^j*n+i):ℝ) ≤ cap j 2 i := by exact_mod_cast off_grid hi N n
  unfold value at h
  rw [depth,Nat.cast_sub (cap_le ..)]
  linarith only [ht,h,hd,mul_nonneg hβ (capped_nonneg s E (factor u * (2^j*n+i) + 2^j))]

private theorem endpoint (hβ : 0 ≤ β) (ht : (L:ℝ) ≤ T) {u : Bool}
    (h : T ≤ value β s E N 0 u n) (hn : ¬ 2 ∣ n) :
    (L:ℝ) ≤ cappedSum s E n := by
  have hz : cap N 2 n = 0 := by
    by_contra he
    exact hn ((dvd_pow_self 2 he).trans (cap_dvd ..))
  simp only [value,Nat.add_zero,hz,Nat.cast_zero,pow_zero] at h
  linarith only [ht,h,mul_nonneg hβ (capped_nonneg s E (factor u*n+1))]

def link (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N j : ℕ) (T : ℝ) (u : Bool) (i : ℕ) :=
  bit (word (fun n => T ≤ value β s E N j u n) (2^j) i)

def cells (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N j : ℕ) (T : ℝ) (u : Bool) (n : ℕ) :=
  ∑ i ∈ range (2^j), link β s E N j T u (2^j*n+i)

private theorem noninteger (hβ : 0 ≤ β) (ht : (L:ℝ) ≤ T)
    (hi : i ∈ Ico 1 (2^j)) (u : Bool) (n : ℕ) :
    link β s E N j T u (2^j*n+i) ≤ bit (crowded s E L j i (i+2^j) n) := by
  unfold link
  by_cases h : word (fun n => T ≤ value β s E N j u n) (2^j) (2^j*n+i)
  · have h₁ := interior hβ ht hi h.1
    have h₂ : T ≤ value β s E N j u (2^j*(n+1)+i) := by
      rw [show 2^j*(n+1)+i = 2^j*n+i+2^j by ring]
      exact h.2.1
    have h₃ := interior hβ ht hi h₂
    rw [show 2^j*(n+1)+i = 2^j*n+(i+2^j) by ring] at h₃
    have ha : crowded s E L j i (i+2^j) n := by
      unfold crowded
      linarith only [h₁,h₃,Nat.cast_nonneg (α := ℝ) (depth j i)]
    exact (bit_le _).trans_eq (bit_yes ha).symm
  rw [bit_no h]
  exact bit_nonneg _

private theorem intervening (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (hβ : 0 ≤ β)
    (ht : (L:ℝ) ≤ T) (hi : i ∈ Ico 1 (2^j)) {u : Bool}
    (h₁ : T ≤ value β s E N 0 u n) (h₂ : T ≤ value β s E N 0 u (n+1))
    (h : T ≤ value β s E N j u (2^j*n+i)) :
    crowded s E L j i 0 n ∨ crowded s E L j i (2^j) n := by
  have hi' := interior hβ ht hi h
  by_cases hn : 2 ∣ n
  · right
    unfold crowded
    rw [show 2^j*n + 2^j = 2^j*(n+1) by ring,sum_scale hs]
    linarith only [hi',endpoint hβ ht h₂ (by omega)]
  left
  unfold crowded
  rw [add_zero,sum_scale hs]
  linarith only [hi',endpoint hβ ht h₁ hn]

private theorem integer (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (hβ : 0 ≤ β)
    (ht : (L:ℝ) ≤ T) (u : Bool) (n : ℕ) :
    link β s E N j T u (2^j*n) ≤ pair β s E N T u n ∧
    pair β s E N T u n ≤ link β s E N j T u (2^j*n) + penalty s E L j n := by
  let f := fun i => bit (crowded s E L j i 0 n) + bit (crowded s E L j i (2^j) n) +
    bit (crowded s E L j i (i+2^j) n)
  have hf i : 0 ≤ f i := add_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  have hp : 0 ≤ penalty s E L j n := sum_nonneg fun i _ => hf i
  unfold link word pair
  simp only [show 2^j*n + 2^j = 2^j*(n+1) by ring,value_scale hs]
  by_cases h : T ≤ value β s E N 0 u n
  · by_cases h' : T ≤ value β s E N 0 u (n+1)
    · simp only [h,h',true_and,bit_yes trivial,one_mul]
      refine ⟨bit_le _,?_⟩
      by_cases hi : ∀ i ∈ Ico 1 (2^j), ¬ T ≤ value β s E N j u (2^j*n+i)
      · rw [bit_yes hi]; exact le_add_of_nonneg_right hp
      push Not at hi
      obtain ⟨i,hi,hv⟩ := hi
      apply le_trans _ (le_add_of_nonneg_left (bit_nonneg _))
      apply le_trans _ (single_le_sum (f := f) (fun i _ => hf i) hi)
      apply le_trans _ (le_add_of_nonneg_right (bit_nonneg _))
      rcases intervening hs hβ ht hi h h' hv with h₀|h₁
      · rw [bit_yes h₀]; exact le_add_of_nonneg_right (bit_nonneg _)
      rw [bit_yes h₁]; exact le_add_of_nonneg_left (bit_nonneg _)
    simp [h',hp]
  simp [h,hp]

theorem cells_bounds (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (hβ : 0 ≤ β)
    (ht : (L:ℝ) ≤ T) (u : Bool) (n : ℕ) :
    pair β s E N T u n ≤ cells β s E N j T u n + penalty s E L j n ∧
    cells β s E N j T u n ≤ pair β s E N T u n + penalty s E L j n := by
  have hI : range (2^j) = insert 0 (Ico 1 (2^j)) := by
    have h : 0 < (2:ℕ)^j := by positivity
    ext i
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  obtain ⟨hl,hu⟩ := integer (E := E) (N := N) (j := j) hs hβ ht u n
  unfold cells
  rw [hI,sum_insert (by simp),add_zero]
  refine ⟨hu.trans (add_le_add_left (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => bit_nonneg _)) _),add_le_add hl ?_⟩
  exact sum_le_sum fun i hi => (noninteger hβ ht hi u n).trans
    (le_add_of_nonneg_left (add_nonneg (bit_nonneg _) (bit_nonneg _)))

end NumberTheory.Distribution.PrimeArcs.Pair
