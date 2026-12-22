module

public import ArithmeticDerivative.RationalFibers.HeightJumps
public import ArithmeticDerivative.RationalFibers.SmallFactor

/-!
# The exact cutoff for ties in the second group
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset Filter NumberTheory.RationalHeight
open scoped Classical

variable {p q N L : ℕ} {y t : ℚ}

/-- Uniform ties imply finiteness even when both signs and all denominators
are allowed in the nonintegral unit equation. -/
theorem Ties.finite (h : Ties L) : exceptions.Finite := by
  obtain ⟨M,hM⟩ := h.no_small_factor
  obtain ⟨K,hK⟩ := small_numerator L
  apply (height_finite (M+K+4*L)).subset
  intro y hy
  have hb := h.den_bound hy.1
  refine height_iff.mpr ⟨?_,?_⟩
  · by_contra! hu
    obtain ⟨p,hp,ho,hd,hl⟩ := hK y hy hb (by omega)
    have hn := Nat.le_of_dvd (A_pos hy.1) (num_dvd y)
    exact hM y hy.1 (by omega) p hp ho hd hl
  have hd := Nat.le_of_dvd (show 0 < 4 * B y by have := B_pos y; positivity) (den_dvd y)
  omega

private theorem prime_bound (hp : p.Prime) (ho : 2 < p) (hn : p^p ≤ N)
    (hq : q.Prime) (hh : height (target p*q) ≤ N) : 4*q ≤ N := by
  by_cases he : p = q
  · subst q
    calc
      _ ≤ p^2 * p := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p^3 := (pow_succ ..).symm
      _ ≤ N := (Nat.pow_le_pow_right hp.pos ho).trans hn
  have ha : A q = 4*q := by
    unfold A
    rw [← Nat.cast_ofNat (R := ℚ) (n := 4),← Nat.cast_mul,Rat.num_natCast,Int.natAbs_natCast]
  have hd : ¬ p ∣ A q := by
    rw [ha]
    have h₁ : p.Coprime 4 := ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right 2
    exact hp.coprime_iff_not_dvd.mp (h₁.mul_right ((Nat.coprime_primes hp hq).mpr he))
  rw [height_uncancelled hp hd,ha] at hh
  exact (le_max_left ..).trans hh

theorem extra_iff (hp : p.Prime) (ho : 2 < p) (hn : p^p ≤ N) :
    target p*y ∈ fiber (target p) N \ main (target p) N ↔
      y ∈ exceptions ∧ height (target p*y) ≤ N := by
  obtain ⟨ha,hb,ht⟩ := target_data hp ho
  rw [Finset.mem_sdiff,mem_fiber,scale_iff hp ho,main,ite_eq_left ⟨ht,hb ▸ hn⟩,ha]
  constructor
  · rintro ⟨⟨hh,hy⟩,hne⟩
    refine ⟨⟨hy,?_⟩,hh⟩
    by_contra! hd
    obtain ⟨q,hq,rfl⟩ := integral_unit hy hd
    exact hne (mem_image.mpr ⟨q,(mem_primes (by decide : 0 < 4)).mpr
      ⟨hq,prime_bound hp ho hn hq hh⟩,rfl⟩)
  rintro ⟨⟨hy,hd⟩,hh⟩
  refine ⟨⟨hh,hy⟩,?_⟩
  intro hn'
  obtain ⟨q,_,he⟩ := mem_image.mp hn'
  rw [← mul_left_cancel₀ ht.1 he,Rat.den_natCast] at hd
  exact (lt_irrefl _ hd)

theorem count (hf : exceptions.Finite) (hp : p.Prime) (ho : 2 < p) (hn : p^p ≤ N) :
    (fiber (target p) N).card =
      (hf.toFinset.filter fun y => height (target p*y) ≤ N).card + (primes 4 N).card := by
  obtain ⟨ha,hb,ht⟩ := target_data hp ho
  rw [split_count,ite_eq_left ⟨ht,hb ▸ hn⟩,ha,remainder]
  congr 1
  symm
  refine card_bij (fun y _ => target p*y) ?_ ?_ ?_
  · intro y hy
    simpa only [extra_iff hp ho hn,mem_filter,Set.Finite.mem_toFinset] using hy
  · intro y₁ _ y₂ _ he
    exact mul_left_cancel₀ ht.1 he
  intro x hx
  obtain ⟨y,rfl⟩ : ∃ y : ℚ, x = target p*y := ⟨x/target p,(mul_div_cancel₀ _ ht.1).symm⟩
  exact ⟨y,by simpa only [extra_iff hp ho hn,mem_filter,Set.Finite.mem_toFinset] using hx,rfl⟩

theorem stratum_four (hN : 4 ≤ N) (ht : t ∈ stratum 4 N) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p^p ≤ N ∧ (t = target p ∨ t = -target p) := by
  obtain ⟨ha,p,hp,hb,he⟩ := (mem_four hN).mp ht
  have ho : 2 < p := by
    have h := t.reduced
    rw [ha,hb] at h
    exact lt_of_le_of_ne hp.two_le (by rintro rfl; contradiction)
  refine ⟨p,hp,ho,he,?_⟩
  have hh := t.num_div_den
  rw [hb] at hh
  rcases Int.natAbs_eq_iff.mp ha with h|h
  · left
    simpa [target,h] using hh.symm
  right
  simpa [target,h,neg_div] using hh.symm

theorem target_nonunit (hp : p.Prime) (ho : 2 < p) :
    target p ≠ 1 ∧ target p ≠ -1 := by
  have ha := (target_data hp ho).1
  constructor <;> intro he <;> rw [he] at ha <;> contradiction

theorem target_four (hp : p.Prime) (ho : 2 < p) (hN : 4 ≤ N) (hn : p^p ≤ N) :
    target p ∈ stratum 4 N := by
  obtain ⟨ha,hb,_⟩ := target_data hp ho
  exact (mem_four hN).mpr ⟨ha,p,hp,hb,hn⟩

theorem second_member :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p^p ≤ N ∧
      (fiber (target p) N).card = second N := by
  filter_upwards [second_block,eventually_ge_atTop 27] with N h hn
  obtain ⟨t,h₁,h₂,he⟩ := second_attained (by omega : 0 < N)
  have ht : t ∈ stratum 4 N := by
    obtain ⟨hp,hm⟩ := target_nonunit Nat.prime_three (by decide)
    have hle := (h _ hp hm).mpr (target_four Nat.prime_three (by decide) (by omega) hn)
    rw [← (h _ h₁ h₂),← he]
    exact hle.trans (le_second hp hm N)
  obtain ⟨p,hp,ho,hp',ht⟩ := stratum_four (by omega) ht
  refine ⟨p,hp,ho,hp',?_⟩
  rcases ht with rfl|rfl
  · exact he.symm
  rw [card_neg] at he
  exact he.symm

end ArithmeticDerivative.RationalFibers.RunnerUp
