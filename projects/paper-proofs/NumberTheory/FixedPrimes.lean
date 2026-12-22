module

public import NumberTheory.ConsecutivePowers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The part of an integer supported on a fixed set of small primes

The two-variable height estimate here is an explicit external premise.
It follows from the p-adic subspace theorem in dimension two. The
finite-line conclusion suffices because the inputs are coprime.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.FixedPrimes

open Real Filter ConsecutivePowers

def Below (k u : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ u → p < k

/-- Split an integer at an arbitrary cutoff, with multiplicities. -/
theorem decompose (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ u v, 0 < u ∧ 0 < v ∧ n = u * v ∧ Below k u ∧ Rough k v := by
  induction n using Nat.strong_induction_on
  next n ih =>
    by_cases hr : Rough k n
    · exact ⟨1,n,by decide,hn,one_mul n |>.symm,
        fun _ hp hd => (hp.not_dvd_one hd).elim,hr⟩
    unfold Rough at hr
    push Not at hr
    obtain ⟨p,hp,hd,hl⟩ := hr
    obtain ⟨u,v,hu,hv,he,hs,ht⟩ := ih (n/p) (Nat.div_lt_self hn hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
    refine ⟨p*u,v,Nat.mul_pos hp.pos hu,hv,?_,?_,ht⟩
    · rw [mul_assoc,← he,Nat.mul_div_cancel' hd]
    intro q hq hdq
    rcases hq.dvd_mul.mp hdq with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
    exact hs _ hq h

/-- Bounds the contribution from a fixed set of primes. The factors
u and v may be any divisors supported below k. -/
def Bound : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, 0 < x → x < y →
    x.Coprime y → ∀ u v : ℕ, u ∣ x → v ∣ y → Below k u → Below k v →
    log u + log v ≤ (1+η)*log y + log ↑(y-x : ℕ)

/-- The special case of the subspace theorem used here, written in
logarithms. A line in the positive quadrant is given by the ratio a/b. -/
def FiniteLines : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ S : Finset (ℕ × ℕ), ∀ x y u v : ℕ,
    0 < x → x < y → u ∣ x → v ∣ y → Below k u → Below k v →
    (1+η)*log y + log ↑(y-x : ℕ) < log u + log v →
    ∃ z ∈ S, 0 < z.2 ∧ x*z.2 = y*z.1

theorem bound_of_lines (h : FiniteLines) : Bound := by
  intro k η hη
  obtain ⟨S,hs⟩ := h k η hη
  filter_upwards [eventually_gt_atTop (S.sup Prod.snd)] with y hy
  intro x hx hxy hc u v h₁ h₂ hu hv
  by_contra! hl
  obtain ⟨z,hz,hp,he⟩ := hs x y u v hx hxy h₁ h₂ hu hv hl
  have hd : y ∣ z.2 := hc.symm.dvd_of_dvd_mul_left ⟨z.1,he⟩
  exact hy.not_ge ((Nat.le_of_dvd hp hd).trans (Finset.le_sup (f := Prod.snd) hz))

end NumberTheory.FixedPrimes
