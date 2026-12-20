module

public import NumberTheory.ValuationEquations.Levels

/-!
# Extremal targets for a prescribed number of levels

An index r forces the next one to be at least r + p^r.
A positive T must reach r + p^r and a negative T must have
absolute value at least p^r - r. Both inequalities are sharp.
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

open Finset

variable {p r s k : ℕ} {T : ℤ}

def step (p r : ℕ) := r + p^r

def cost (p r : ℕ) := p^r - r

/-- The first possible successive indices, starting at zero. -/
def record (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => step p (record p k)

theorem step_strict (hp : 1 < p) : StrictMono (step p) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) hij.le)

theorem step_gt (hp : 1 < p) (r : ℕ) : r < step p r :=
  Nat.lt_add_of_pos_right (pow_pos (Nat.zero_lt_of_lt hp) r)

theorem record_strict (hp : 1 < p) : StrictMono (record p) :=
  strictMono_nat_of_lt_succ fun _ => step_gt hp _

theorem cost_add (hp : 1 < p) (r : ℕ) : cost p r + r = p^r :=
  Nat.sub_add_cancel (Nat.lt_pow_self hp).le

theorem cost_pos (hp : 1 < p) (r : ℕ) : 0 < cost p r :=
  Nat.sub_pos_of_lt (Nat.lt_pow_self hp)

theorem cost_mono (hp : 1 < p) : Monotone (cost p) := by
  apply monotone_nat_of_le_succ
  intro r
  have := Nat.pow_lt_pow_right hp (show r < r+1 by omega)
  unfold cost
  omega

theorem cost_strict (hp : 1 < p) (hr : 0 < r) (h : r < s) :
    cost p r < cost p s := by
  apply lt_of_lt_of_le _ (cost_mono hp h)
  have h' := Nat.mul_le_mul_left (p^r) hp
  have := Nat.lt_pow_self hp (n := r)
  unfold cost
  rw [pow_succ]
  omega

theorem Eligible.pos (hp : 1 < p) (hr : Eligible p T r) (ht : 0 ≤ T) :
    (step p r : ℤ) ≤ T := by
  have h := hr.size
  have := Nat.lt_pow_self hp (n := r)
  unfold step
  omega

theorem Eligible.neg (hp : 1 < p) (hr : Eligible p T r) (ht : T < 0) :
    (cost p r : ℤ) ≤ -T := by
  have h := hr.size
  have := cost_add hp r
  omega

theorem large_index (hp : 1 < p) (h : k+1 ≤ (levels p T).card) :
    ∃ r, Eligible p T r ∧ record p k ≤ r := by
  suffices ∀ A : Finset ℕ, (∀ i ∈ A, Eligible p T i) → k+1 ≤ A.card →
      ∃ r ∈ A, record p k ≤ r by
    obtain ⟨r,hr,he⟩ := this (levels p T) (fun _ hi => (mem_levels hp).mp hi) h
    exact ⟨_,(mem_levels hp).mp hr,he⟩
  clear h
  induction k with
  | zero =>
    intro A ha hc
    obtain ⟨i,hi⟩ := card_pos.mp hc
    exact ⟨i,hi,Nat.zero_le _⟩
  | succ k ih =>
    intro A ha hc
    have hn : A.Nonempty := card_pos.mp (by omega)
    let r := A.max' hn
    have hr : r ∈ A := max'_mem _ _
    obtain ⟨i,hi,hk⟩ := ih (A.erase r) (fun _ h => ha _ (mem_erase.mp h).2)
      (by rw [card_erase_of_mem hr]; omega)
    have hir : i < r := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hi).2) (mem_erase.mp hi).1
    have hg := (ha i (mem_erase.mp hi).2).gap (ha _ hr) hir
    exact ⟨_,hr,((step_strict hp).monotone hk).trans hg⟩

theorem pos_bound (hp : 1 < p) (ht : 0 ≤ T) (h : k+1 ≤ (levels p T).card) :
    (record p (k+1) : ℤ) ≤ T := by
  obtain ⟨_,hr,hk⟩ := large_index hp h
  exact le_trans (Int.ofNat_le.mpr ((step_strict hp).monotone hk)) (hr.pos hp ht)

theorem neg_bound (hp : 1 < p) (ht : T < 0) (h : k+1 ≤ (levels p T).card) :
    (cost p (record p k) : ℤ) ≤ -T := by
  obtain ⟨_,hr,hk⟩ := large_index hp h
  exact le_trans (Int.ofNat_le.mpr (cost_mono hp hk)) (hr.neg hp ht)

theorem below (hp : 1 < p) (hr : r ∈ levels p (s:ℤ)) : r < s := by
  have h := ((mem_levels hp).mp hr).pos hp (by omega)
  have := step_gt hp r
  omega

/-- The smaller indices are exactly the indices for the largest index
viewed as a new target level. -/
theorem decompose (hp : 1 < p) (hr : Eligible p T r)
    (hm : ∀ s, Eligible p T s → s ≤ r) :
    levels p T = insert r (levels p r) := by
  ext s
  rw [mem_insert,mem_levels hp]
  constructor
  · intro hs
    rcases (hm _ hs).eq_or_lt with h|h
    · exact .inl h
    have hd := (pow_dvd_pow _ h).trans hr.1
    exact .inr ((mem_levels hp).mpr (hs.shift (by simpa using dvd_neg.mpr hd)))
  · rintro (rfl|hs)
    · exact hr
    exact ((mem_levels hp).mp hs).shift ((pow_dvd_pow _ (below hp hs)).trans hr.1)

theorem decompose_card (hp : 1 < p) (hr : Eligible p T r)
    (hm : ∀ s, Eligible p T s → s ≤ r) :
    (levels p T).card = (levels p r).card + 1 := by
  rw [decompose hp hr hm,card_insert_of_notMem (fun h => (below hp h).false)]

theorem not_dvd (hp : 1 < p) (r : ℕ) : ¬(p : ℤ)^(r+1) ∣ (p : ℤ)^r := by
  rw [← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd_natCast]
  exact fun h => (Nat.pow_lt_pow_right hp (show r < r+1 by omega)).not_ge
    (Nat.le_of_dvd (pow_pos (Nat.zero_lt_of_lt hp) _) h)

theorem step_levels (hp : 1 < p) (r : ℕ) :
    levels p (step p r) = insert r (levels p r) := by
  apply decompose hp
  · have he : (step p r : ℤ) - r = (p:ℤ)^r := by simp [step]
    rw [Eligible,he]
    exact ⟨dvd_refl _,not_dvd hp _⟩
  intro s hs
  exact (step_strict hp).le_iff_le.mp (Int.ofNat_le.mp (hs.pos hp (by omega)))

theorem step_card (hp : 1 < p) (r : ℕ) :
    (levels p (step p r)).card = (levels p r).card + 1 := by
  rw [step_levels hp,card_insert_of_notMem (fun h => (below hp h).false)]

theorem cost_card (hp : 1 < p) (hr : 0 < r) :
    (levels p (-(cost p r:ℤ))).card = (levels p r).card + 1 := by
  apply decompose_card hp
  · have he : -(cost p r:ℤ) - r = -(p:ℤ)^r := by
      rw [← Nat.cast_pow]
      have := cost_add hp r
      omega
    rw [Eligible,he,dvd_neg,dvd_neg]
    exact ⟨dvd_refl _,not_dvd hp _⟩
  intro s hs
  have h := hs.neg hp (by have := cost_pos hp r; omega)
  by_contra! he
  have := cost_strict hp hr he
  omega

theorem zero_levels (hp : 1 < p) : levels p 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  exact Nat.not_lt_zero _ (below hp (s := 0) (by simpa using hi))

theorem record_card (hp : 1 < p) (k : ℕ) :
    (levels p (record p k)).card = k := by
  induction k with
  | zero => simp [record,zero_levels hp]
  | succ k ih => rw [record,step_card hp,ih]

end NumberTheory.ValuationEquations
