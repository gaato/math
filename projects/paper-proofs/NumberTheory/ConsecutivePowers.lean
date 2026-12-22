module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two neighboring integers with prescribed powers of 2 and 3

The cofactors can avoid all primes below any fixed cutoff. The cost
relative to the prescribed powers depends only on the cutoff.
-/

@[expose] public section
namespace NumberTheory.ConsecutivePowers

open Finset

/-- Every prime divisor is at least M. -/
def Rough (M u : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ u → M ≤ p

private def primes (M : ℕ) := (range M).filter fun p => p.Prime ∧ 3 < p

private def extra (M : ℕ) := ∏ p ∈ primes M, p

private theorem extra_pos (M : ℕ) : 0 < extra M :=
  prod_pos fun _ h => (mem_filter.mp h).2.1.pos

private theorem extra_coprime (M : ℕ) {q : ℕ} (hq : q.Prime) (hl : q ≤ 3) :
    q.Coprime (extra M) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨_,hp,hn⟩ := mem_filter.mp hp
  exact (Nat.coprime_primes hq hp).mpr (by omega)

private theorem residue {k l : ℕ} (M : ℕ) :
    ∃ z < 2^k*2 * (3^l*3) * extra M,
      z ≡ 2^k [MOD 2^k*2] ∧ z+1 ≡ 3^l [MOD 3^l*3] ∧ z ≡ 1 [MOD extra M] := by
  have hc : (2^k*2).Coprime (3^l*3) := by
    rw [← pow_succ, ← pow_succ]
    exact (show Nat.Coprime 2 3 by decide).pow _ _
  have hd : (2^k*2 * (3^l*3)).Coprime (extra M) := by
    rw [← pow_succ, ← pow_succ]
    exact ((extra_coprime M Nat.prime_two (by decide)).pow_left _).mul_left
      ((extra_coprime M Nat.prime_three le_rfl).pow_left _)
  let r := Nat.chineseRemainder hc (2^k) (3^l-1)
  let z := Nat.chineseRemainder hd r.val 1
  have he := extra_pos M
  have hv := ((z.property.1.of_dvd (dvd_mul_left _ _)).trans r.property.2).add_right 1
  rw [Nat.sub_add_cancel (show 0 < 3^l by positivity)] at hv
  exact ⟨z,Nat.chineseRemainder_lt_mul hd _ _ (by positivity) he.ne',
    (z.property.1.of_dvd (dvd_mul_right _ _)).trans r.property.1,hv,z.property.2⟩

private theorem cofactor {p u n : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hn : n ≡ u [MOD u*p]) : ∃ v, n = u*v ∧ ¬ p ∣ v := by
  obtain ⟨v,hv⟩ := (hn.dvd_iff (dvd_mul_right _ _)).mpr (dvd_refl u)
  have he : u*v ≡ u*1 [MOD u*p] := by rwa [← hv,mul_one]
  exact ⟨v,hv,fun h => hp.not_dvd_one
    (((he.mul_left_cancel' hu.ne').dvd_iff (dvd_refl _)).mp h)⟩

/-- An explicit size bound independent of k and l. -/
theorem neighbors (M : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ k l : ℕ, 0 < k → 0 < l →
      ∃ n u v : ℕ, 2^k*3^l ≤ n ∧ n+1 ≤ C*(2^k*3^l) ∧
        n = 2^k*u ∧ n+1 = 3^l*v ∧ Rough M u ∧ Rough M v := by
  have hw := extra_pos M
  refine ⟨12 * extra M,by positivity,?_⟩
  intro k l hk hl
  obtain ⟨z,hz,ha,hb,hc⟩ := residue (k := k) (l := l) M
  let P := 2^k*2 * (3^l*3) * extra M
  let n := z+P
  have h : n ≡ z [MOD P] := by simp [n,Nat.ModEq]
  obtain ⟨u,hu,hu'⟩ := cofactor Nat.prime_two (by positivity : 0 < 2^k)
    ((h.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans ha)
  obtain ⟨v,hv,hv'⟩ := cofactor Nat.prime_three (by positivity : 0 < 3^l)
    (((h.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).add_right 1).trans hb)
  have h₁ := (h.of_dvd (dvd_mul_left _ _)).trans hc
  have h₂ : 2 ∣ n := hu.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') u
  have h₃ : 3 ∣ n+1 := by rw [hv]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 hl.ne') v
  have hex (p : ℕ) (hp : p.Prime) (hlt : p < M) (hs : 3 < p) :
      n ≡ 1 [MOD p] := h₁.of_dvd (dvd_prod_of_mem id
        (show p ∈ primes M from mem_filter.mpr ⟨mem_range.mpr hlt,hp,hs⟩))
  have he : P = 6 * extra M * (2^k*3^l) := by unfold P; ring
  refine ⟨n,u,v,?_,?_,hu,hv,?_,?_⟩
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 6*extra M)).trans
      (he ▸ Nat.le_add_left P z)
  · have hcap : n+1 ≤ P+P := by change z < P at hz; unfold n; omega
    exact hcap.trans_eq (by rw [he]; ring)
  · intro p hp hd
    by_contra! hlt
    have hn : p ∣ n := hu.symm ▸ dvd_mul_of_dvd_right hd _
    have hs : 3 < p := by
      have := hp.two_le
      have hne : p ≠ 2 := by rintro rfl; contradiction
      have hne' : p ≠ 3 := by
        rintro rfl
        exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right hn).mp h₃)
      omega
    exact hp.not_dvd_one (((hex p hp hlt hs).dvd_iff (dvd_refl p)).mp hn)
  · intro p hp hd
    by_contra! hlt
    have hn : p ∣ n+1 := by rw [hv]; exact dvd_mul_of_dvd_right hd _
    have hs : 3 < p := by
      have := hp.two_le
      have hne : p ≠ 3 := by rintro rfl; contradiction
      have hne' : p ≠ 2 := by
        rintro rfl
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h₂).mp hn)
      omega
    have := Nat.le_of_dvd (by decide : 0 < 1+1)
      ((((hex p hp hlt hs).add_right 1).dvd_iff (dvd_refl p)).mp hn)
    omega

end NumberTheory.ConsecutivePowers
