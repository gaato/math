module

public import NumberTheory.ResiduePatterns.Blocks
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Separation of finite sums over primes
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory
open Finset

variable {S : Finset ℕ} {p d : ℕ} {c : ℤ}

/-- The denominators in a finite sum over marked primes. -/
def denominator (S : Finset ℕ) := ∏ p ∈ S, p

theorem denominator_pos (hS : ∀ p ∈ S, Nat.Prime p) : 0 < denominator S :=
  prod_pos fun p hp => (hS p hp).pos

/-- A sufficiently small sum of this form must vanish, and a prime
in the denominator must divide its own numerator. -/
theorem integer_gap (hS : ∀ p ∈ S, Nat.Prime p) (g : ℕ → ℤ)
    (h : |∑ q ∈ S, (g q:ℝ)/q| < 1/(denominator S:ℝ)) (hp : p ∈ S) : (p:ℤ) ∣ g p := by
  let u (q) := g q * (denominator (S.erase q):ℤ)
  have hd : (0:ℝ) < denominator S := by exact_mod_cast denominator_pos hS
  have htotal : (↑(∑ q ∈ S, u q):ℝ) = (∑ q ∈ S, (g q:ℝ)/q) * denominator S := by
    rw [Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro q hq
    have hpos := (hS q hq).pos
    have he : denominator S = q * denominator (S.erase q) := (mul_prod_erase S id hq).symm
    unfold u
    rw [he]
    push_cast
    field_simp
  have hz : ∑ q ∈ S, u q = 0 := by
    have ht : |(↑(∑ q ∈ S, u q):ℝ)| < 1 := by
      rw [htotal,abs_mul,abs_of_pos hd]
      exact (lt_div_iff₀ hd).mp h
    have ht' : |∑ q ∈ S, u q| < 1 := by exact_mod_cast ht
    rw [abs_lt] at ht'
    omega
  have hu : (p:ℤ) ∣ u p := by
    have he : (p:ℤ) ∣ ∑ q ∈ S.erase p, u q := by
      refine dvd_sum fun q hq => dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ?_) _
      exact dvd_prod_of_mem id (mem_erase.mpr ⟨(mem_erase.mp hq).1.symm,hp⟩)
    rw [← add_sum_erase _ _ hp] at hz
    exact (dvd_add_left he).mp (hz.symm ▸ dvd_zero _)
  have hc : p.Coprime (denominator (S.erase p)) := by
    rw [denominator,Nat.coprime_prod_right_iff]
    intro q hq
    exact (Nat.coprime_primes (hS _ hp) (hS _ (mem_erase.mp hq).2)).mpr (mem_erase.mp hq).1.symm
  unfold u at hu
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hu
  exact Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_right hu)

/-- Along progressions modulo d, only the marked denominators change.
Comparing exact valuation one with the residue one forces coefficient c. -/
def Pattern (S : Finset ℕ) (d : ℕ) (t : ℕ → ℝ) (c : ℤ) : Prop :=
  ∀ n m : ℕ, n ≡ m [MOD d] → ∃ g : ℕ → ℤ,
    t n - t m = ∑ q ∈ S, (g q:ℝ)/q ∧
    ∀ p ∈ S, p ∣ n → ¬p^2 ∣ n → m ≡ 1 [MOD p] → g p = c

variable {t u : ℕ → ℝ} {e : ℕ} {b : ℤ}

theorem Pattern.add (ht : Pattern S d t c) (hu : Pattern S e u b) :
    Pattern S (d*e) (fun n => t n + u n) (c+b) := by
  intro n m h
  obtain ⟨g,hg,hg'⟩ := ht n m (h.of_dvd (dvd_mul_right ..))
  obtain ⟨f,hf,hf'⟩ := hu n m (h.of_dvd (dvd_mul_left ..))
  refine ⟨fun q => g q + f q,?_,fun p hp hn hn' hm => by
    simp only [hg' p hp hn hn' hm,hf' p hp hn hn' hm]⟩
  simp only [Int.cast_add,add_div,sum_add_distrib,← hg,← hf]
  ring

theorem Pattern.mul (ht : Pattern S d t c) (a : ℤ) :
    Pattern S d (fun n => (a:ℝ) * t n) (a*c) := by
  intro n m h
  obtain ⟨g,hg,hg'⟩ := ht n m h
  refine ⟨fun q => a*g q,?_,fun p hp hn hn' hm => by simp only [hg' p hp hn hn' hm]⟩
  rw [← mul_sub,hg,mul_sum]
  simp only [Int.cast_mul,mul_div_assoc]

theorem Pattern.separates_of_not_dvd (ht : Pattern S d t c) (hS : ∀ p ∈ S, Nat.Prime p)
    (hb : ∀ p ∈ S, ¬ (p:ℤ) ∣ c)
    (x : ℝ) (n : ℕ) (hn : |t n - x| < (1/(denominator S:ℝ))/2)
    (m : ℕ) (hm : |t m - x| < (1/(denominator S:ℝ))/2)
    (h : n ≡ m [MOD d]) (p : ℕ) (hp : p ∈ S)
    (hd : p ∣ n) (hd' : ¬p^2 ∣ n) (hr : m ≡ 1 [MOD p]) : False := by
  obtain ⟨g,hg,hg'⟩ := ht n m h
  have hu : |∑ q ∈ S, (g q:ℝ)/q| < 1/(denominator S:ℝ) := by
    rw [← hg]
    linarith only [hn,hm,abs_sub_le (t n) x (t m),abs_sub_comm x (t m)]
  have hv := integer_gap hS g hu hp
  rw [hg' p hp hd hd' hr] at hv
  exact hb p hp hv

theorem Pattern.separates (ht : Pattern S d t c) (hS : ∀ p ∈ S, Nat.Prime p)
    (hb : ∀ p ∈ S, c.natAbs < p) (hc : c ≠ 0)
    (x : ℝ) (n : ℕ) (hn : |t n - x| < (1/(denominator S:ℝ))/2)
    (m : ℕ) (hm : |t m - x| < (1/(denominator S:ℝ))/2)
    (h : n ≡ m [MOD d]) (p : ℕ) (hp : p ∈ S)
    (hd : p ∣ n) (hd' : ¬p^2 ∣ n) (hr : m ≡ 1 [MOD p]) : False :=
  ht.separates_of_not_dvd hS (fun q hq hv => (hb q hq).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hv))) x n hn m hm h p hp hd hd' hr

end NumberTheory.ResiduePatterns
