module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Schinzel's hypothesis H and an irreducibility test

The applications here use polynomials of degree at most three. Absence of a
fixed prime divisor makes each form primitive. Irreducibility can then
be tested over a finite field without a separate content computation.
-/

@[expose] public section
namespace NumberTheory

open Polynomial

/-- Schinzel's hypothesis H, using lists and nonnegative parameters.
Primality of the natural part requires a positive integer value. -/
def SchinzelH : Prop :=
  ∀ fs : List ℤ[X],
    (∀ f ∈ fs, 0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f) →
    (∀ l : ℕ, l.Prime → ∃ u : ℕ, ¬ (l : ℤ) ∣ fs.prod.eval (u : ℤ)) →
    ∀ M : ℕ, ∃ u : ℕ, M < u ∧ ∀ f ∈ fs, (f.eval (u : ℤ)).toNat.Prime

namespace SchinzelH

/-- Two coprime evaluations certify the local condition for all primes. -/
theorem local_of_coprime {fs : List ℤ[X]} {a b : ℕ}
    (hc : IsCoprime (fs.prod.eval (a : ℤ)) (fs.prod.eval (b : ℤ))) (l : ℕ) (hl : l.Prime) :
    ∃ u : ℕ, ¬ (l : ℤ) ∣ fs.prod.eval (u : ℤ) := by
  by_contra! h
  have he := hc.isUnit_of_dvd' (x := (l : ℤ)) (h a) (h b)
  exact hl.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp he)

theorem prime_eval {fs : List ℤ[X]} {u : ℕ} (h : ∀ f ∈ fs, (f.eval (u : ℤ)).toNat.Prime)
    (g : ℤ[X]) (hg : g ∈ fs) (v : ℕ) (hv : g.eval (u : ℤ) = v) : v.Prime := by
  simpa only [hv, Int.toNat_natCast] using h g hg

variable {forms : List ℤ[X]} {f : ℤ[X]}
    (local_condition : ∀ l : ℕ, l.Prime → ∃ u : ℕ, ¬ (l : ℤ) ∣ forms.prod.eval (u : ℤ))
    (hf : f ∈ forms)

include local_condition hf

/-- If reduction preserves the degree, a factor that becomes a unit was
constant. The local condition then forces it to be a unit over ℤ. -/
private theorem lift_irreducible {l : ℕ} [Fact l.Prime]
    (hd : (f.map (Int.castRingHom (ZMod l))).natDegree = f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom (ZMod l)))) : Irreducible f := by
  let φ := Int.castRingHom (ZMod l)
  have unit (g : ℤ[X]) (hg : g ∣ f) (hz : g.natDegree = 0) : IsUnit g := by
    have hdvd := hg.trans (List.dvd_prod hf)
    rw [eq_C_of_natDegree_eq_zero hz] at hdvd ⊢
    apply isUnit_C.mpr
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨u, hu⟩ := local_condition p hp
    exact hu ((Int.natCast_dvd.mpr hd).trans (by simpa using eval_dvd (x := (u : ℤ)) hdvd))
  refine ⟨fun hu => hi.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro a b hab
  have h0 : f ≠ 0 := fun h => hi.ne_zero (by rw [h, Polynomial.map_zero])
  have hn := mul_ne_zero_iff.mp (hab ▸ h0 : a * b ≠ 0)
  have h : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hd' : (a.map φ * b.map φ).natDegree = a.natDegree + b.natDegree := by
    rw [← h, hd, hab, natDegree_mul hn.1 hn.2]
  have hb := natDegree_mul_le (p := a.map φ) (q := b.map φ)
  have ha₁ := natDegree_map_le (f := φ) (p := a)
  have hb₁ := natDegree_map_le (f := φ) (p := b)
  rcases hi.isUnit_or_isUnit h with ha | hb'
  · have := natDegree_eq_zero_of_isUnit ha
    exact Or.inl (unit a (dvd_of_mul_right_eq b hab.symm) (by omega))
  · have := natDegree_eq_zero_of_isUnit hb'
    exact Or.inr (unit b (dvd_of_mul_left_eq a hab.symm) (by omega))

/-- Check the hypotheses on an individual form by reduction modulo l.
The test prime can be different for each form in the list. -/
theorem check_form (d : ℕ) (a : ℤ) (l : ℕ) (hl : l.Prime)
    (hle : f.natDegree ≤ d) (hc : f.coeff d = a) (hpos : 0 < a)
    (hd' : d ∈ Finset.Icc 1 3) (ha' : (a : ZMod l) ≠ 0)
    (hp : d = 1 ∨ ∀ x : ZMod l, ¬ IsRoot (f.map (Int.castRingHom (ZMod l))) x) :
    0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f := by
  let : Fact l.Prime := ⟨hl⟩
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (hc.symm ▸ hpos.ne')
  have ha : f.leadingCoeff = a := by rw [leadingCoeff, hd, hc]
  have he := natDegree_map_of_leadingCoeff_ne_zero (p := f) (Int.castRingHom (ZMod l))
    (by rw [ha]; exact ha')
  refine ⟨hd.symm ▸ (Finset.mem_Icc.mp hd').1, by rw [ha]; exact hpos,
    lift_irreducible local_condition hf he ?_⟩
  rcases hp with h | h
  · exact irreducible_of_natDegree_eq_one (he.trans (hd.trans h))
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rwa [he, hd]) h

end SchinzelH
end NumberTheory
