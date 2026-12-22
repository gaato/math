module

public import ArithmeticDerivative.RationalFibers.UnitCutoff

/-!
# Which primes attain the second largest rational fiber?
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset Filter NumberTheory.RationalHeight
open scoped Classical

variable {L : ℕ}

/-- Largest reduced denominator of 4y over the exceptional inputs. -/
def Cutoff (L : ℕ) : Prop :=
  (∃ y ∈ exceptions, B y = L) ∧ ∀ y ∈ exceptions, B y ≤ L

theorem cutoff_exists (hf : exceptions.Finite) : ∃ L, Cutoff L := by
  have he : hf.toFinset.Nonempty :=
    ⟨-5/4,hf.mem_toFinset.mpr (show Dq (-5/4) = 1 ∧ 1 < (-5/4:ℚ).den by decide +kernel)⟩
  obtain ⟨y,hy,hh⟩ := exists_max_image _ B he
  exact ⟨B y,⟨y,hf.mem_toFinset.mp hy,rfl⟩,fun z hz => hh z (hf.mem_toFinset.mpr hz)⟩

theorem Cutoff.pos (hc : Cutoff L) : 0 < L := by
  obtain ⟨y,_,rfl⟩ := hc.1
  exact B_pos _

private theorem fits {p N : ℕ} {y : ℚ} (hp : p.Prime) (ha : A y ≤ N) (hb : B y*p^p ≤ N) :
    height (target p*y) ≤ N :=
  (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos p))).trans
    ((height_product y hp.pos).le.trans (max_le ha hb))

/-- For a finite exceptional set the common maximum is attained exactly
when every scaled exceptional input fits. If the largest denominator
does not fit, p is too large to cancel its numerator. -/
theorem fits_iff (hf : exceptions.Finite) (hc : Cutoff L) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → 2 < p → p^p ≤ N →
      ((fiber (target p) N).card = hf.toFinset.card + (primes 4 N).card ↔ L*p^p ≤ N) := by
  obtain ⟨M,hM⟩ := (hf.image A).exists_le
  have ha (y : ℚ) (hy : y ∈ exceptions) : A y ≤ M := hM _ ⟨y,hy,rfl⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (L*M^M)]
    with N hn hu p hp ho hq
  rw [count hf hp ho hq,add_left_inj]
  have he := filter_subset (fun y => height (target p*y) ≤ N) hf.toFinset
  constructor
  · intro h
    by_contra! hl
    have hmp : M < p := by
      by_contra! hle
      have hh := (Nat.pow_le_pow_left hle p).trans
        (Nat.pow_le_pow_right (hp.pos.trans_le hle) hle)
      exact hl.not_ge ((Nat.mul_le_mul_left L hh).trans hu)
    obtain ⟨y,hy,hb⟩ := hc.1
    have h' := eq_of_subset_of_card_le he h.ge
    have hm := hf.mem_toFinset.mpr hy
    have hh := (mem_filter.mp (h'.symm ▸ hm :
      y ∈ hf.toFinset.filter fun y => height (target p*y) ≤ N)).2
    have hnd := Nat.not_dvd_of_pos_of_lt (A_pos hy.1) ((ha y hy).trans_lt hmp)
    rw [height_uncancelled hp hnd,hb] at hh
    exact hl.not_ge ((le_max_right ..).trans hh)
  intro h
  rw [filter_eq_self.mpr]
  intro y hy
  have hy' := hf.mem_toFinset.mp hy
  exact fits hp ((ha y hy').trans hn) ((Nat.mul_le_mul_right _ (hc.2 y hy')).trans h)

theorem exact_second (hf : exceptions.Finite) :
    ∀ᶠ N : ℕ in atTop, second N = hf.toFinset.card + (primes 4 N).card := by
  obtain ⟨L,hc⟩ := cutoff_exists hf
  filter_upwards [fits_iff hf hc,second_member,eventually_ge_atTop (L*3^3)]
    with N h h' hn
  obtain ⟨p,hp,ho,hh,he⟩ := h'
  apply le_antisymm
  · rw [← he,count hf hp ho hh]
    exact Nat.add_le_add_right (card_le_card (filter_subset ..)) _
  have h₃ := (h 3 Nat.prime_three (by decide)
    ((Nat.le_mul_of_pos_left _ hc.pos).trans hn)).mpr hn
  obtain ⟨ha,hb⟩ := target_nonunit Nat.prime_three (by decide)
  exact h₃.symm.le.trans (le_second ha hb N)

/-- The full set of winning prime indices when the exception set is finite. -/
theorem winners (hf : exceptions.Finite) (hc : Cutoff L) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → 2 < p →
      ((fiber (target p) N).card = second N ↔ L*p^p ≤ N) := by
  filter_upwards [exact_second hf,fits_iff hf hc,second_block,eventually_ge_atTop 4]
    with N he hh hs hn p hp ho
  rw [he]
  by_cases h : p^p ≤ N
  · exact hh p hp ho h
  obtain ⟨h₁,h₂⟩ := target_nonunit hp ho
  refine iff_of_false (fun ht => h ?_) (fun hl => h ((Nat.le_mul_of_pos_left _ hc.pos).trans hl))
  have hm := (hs _ h₁ h₂).mp (ht.symm ▸ Nat.le_add_left _ hf.toFinset.card)
  rw [← (target_data hp ho).2.1]
  exact ((mem_stratum hn).mp hm).2.1

/-- Even the one-sided assertion that some uniform initial range of
prime targets ties for second is equivalent to finiteness. -/
theorem ties_iff : Ties L ↔ exceptions.Finite ∧ ∀ y ∈ exceptions, B y ≤ L := by
  refine ⟨fun h => ⟨h.finite,fun _ hy => h.den_bound hy.1⟩,?_⟩
  rintro ⟨hf,hl⟩
  obtain ⟨K,hc⟩ := cutoff_exists hf
  obtain ⟨y,hy,hb⟩ := hc.1
  have hkl := hb ▸ hl y hy
  exact (winners hf hc).mono fun N h p hp ho hn =>
    (h p hp ho).mpr ((Nat.mul_le_mul_right _ hkl).trans hn)

theorem finite_iff : exceptions.Finite ↔ ∃ L, Ties L := by
  refine ⟨fun hf => ?_,fun ⟨_,h⟩ => h.finite⟩
  obtain ⟨L,hc⟩ := cutoff_exists hf
  exact ⟨L,ties_iff.mpr ⟨hf,hc.2⟩⟩

/-- With a finite exceptional set, only the largest prime index with
p^p ≤ N can miss second place once N is sufficiently large. -/
theorem below_largest (hf : exceptions.Finite) :
    ∀ᶠ N : ℕ in atTop, ∀ p q : ℕ, p.Prime → 2 < p → p < q → q^q ≤ N →
      (fiber (target p) N).card = second N := by
  obtain ⟨L,hc⟩ := cutoff_exists hf
  filter_upwards [winners hf hc,eventually_ge_atTop (L*L^L)] with N hw hn p q hp ho hl hq
  apply (hw p hp ho).mpr
  rcases le_total p L with h|h
  · exact (Nat.mul_le_mul_left L ((Nat.pow_le_pow_left h p).trans
      (Nat.pow_le_pow_right hc.pos h))).trans hn
  calc
    _ ≤ p*p^p := Nat.mul_le_mul_right _ h
    _ = p^(p+1) := (pow_succ' ..).symm
    _ ≤ q^(p+1) := Nat.pow_le_pow_left hl.le _
    _ ≤ q^q := Nat.pow_le_pow_right (hp.pos.trans hl) hl
    _ ≤ N := hq

/-- For large N this lists every second-place target, with both signs. -/
theorem second_iff (hf : exceptions.Finite) (hc : Cutoff L) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ,
      (t ≠ 1 ∧ t ≠ -1 ∧ (fiber t N).card = second N) ↔
        ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L*p^p ≤ N ∧ (t = target p ∨ t = -target p) := by
  filter_upwards [winners hf hc,second_block,exact_second hf,eventually_ge_atTop 4]
    with N hw hs he hN t
  constructor
  · rintro ⟨ha,hb,ht⟩
    have hm := (hs t ha hb).mp (show (primes 4 N).card ≤ (fiber t N).card by
      rw [ht,he]; exact Nat.le_add_left ..)
    obtain ⟨p,hp,ho,_,hv⟩ := stratum_four hN hm
    refine ⟨p,hp,ho,(hw p hp ho).mp ?_,hv⟩
    rcases hv with rfl|rfl
    · exact ht
    rwa [card_neg] at ht
  rintro ⟨p,hp,ho,hl,hv⟩
  obtain ⟨ha,hb⟩ := target_nonunit hp ho
  have ht := (hw p hp ho).mpr hl
  rcases hv with rfl|rfl
  · exact ⟨ha,hb,ht⟩
  exact ⟨fun h => hb (neg_eq_iff_eq_neg.mp h),fun h => ha (neg_injective h),
    (card_neg _ _).trans ht⟩

end ArithmeticDerivative.RationalFibers.RunnerUp
