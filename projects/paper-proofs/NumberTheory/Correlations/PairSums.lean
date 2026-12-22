module

public import NumberTheory.Correlations.SumRecovery
import Mathlib.Tactic.Linarith

/-!
# The sum and difference of two positive shifts

For two shifts the hypothesis on the small primes is vacuous. The two
unordered exponents at each prime are those of the gcd and the lcm.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

private theorem pair_exponents {a b c d : ℕ} :
    a ::ₘ b ::ₘ (0 : Multiset ℕ) = c ::ₘ d ::ₘ 0 ↔
      a ⊓ b = c ⊓ d ∧ a ⊔ b = c ⊔ d := by
  have ord (i j : ℕ) : (i ⊓ j) ::ₘ (i ⊔ j) ::ₘ (0 : Multiset ℕ) = i ::ₘ j ::ₘ 0 := by
    rcases le_total i j with h|h
    · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
    rw [inf_eq_right.mpr h,sup_eq_left.mpr h,Multiset.cons_swap]
  refine ⟨fun h => ?_,fun ⟨hi,hj⟩ => ?_⟩
  · have hx : a = c ∨ a = d := by
      have hh := (show a ∈ c ::ₘ d ::ₘ (0 : Multiset ℕ) from h ▸ Multiset.mem_cons_self ..)
      simpa using hh
    rcases hx with rfl|rfl
    · simp at h
      simp [h]
    · rw [Multiset.cons_swap c] at h
      simp at h
      simp [h,inf_comm,sup_comm]
  · rw [← ord a b,← ord c d,hi,hj]

/-- A pair sum recovers the gcd and lcm of its two positive shifts. -/
theorem coefficient_pair_iff {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    coefficient a + coefficient b = coefficient c + coefficient d ↔
      a.gcd b = c.gcd d ∧ a.lcm b = c.lcm d := by
  have ht := coefficient_sum_iff (A := a ::ₘ b ::ₘ 0) (B := c ::ₘ d ::ₘ 0)
    (by simp [ha.symm,hb.symm]) (by simp [hc.symm,hd.symm]) (by simp)
    (fun p hp hk => False.elim ((not_lt.mpr hp.two_le) (by simpa using hk)))
  simp only [exponents,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,pair_exponents] at ht
  rw [ht]
  have factors (p) :
      ((a.gcd b).factorization p = (c.gcd d).factorization p ∧
        (a.lcm b).factorization p = (c.lcm d).factorization p) ↔
      (a.factorization p ⊓ b.factorization p = c.factorization p ⊓ d.factorization p ∧
        a.factorization p ⊔ b.factorization p = c.factorization p ⊔ d.factorization p) := by
    rw [Nat.factorization_gcd ha hb,Nat.factorization_gcd hc hd,Nat.factorization_lcm ha hb,
      Nat.factorization_lcm hc hd,Finsupp.inf_apply,Finsupp.inf_apply,Finsupp.sup_apply,
      Finsupp.sup_apply]
  constructor
  · intro h
    have he (p : ℕ) := (factors p).mpr (by
      by_cases hp : p.Prime
      · exact h p hp
      simp [Nat.factorization_eq_zero_of_not_prime _ hp])
    exact ⟨Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hc)
      (fun p => (he p).1),Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ha hb)
        (Nat.lcm_ne_zero hc hd) (fun p => (he p).2)⟩
  · rintro ⟨hg,hl⟩ p _
    exact (factors p).mp (by rw [hg,hl]; exact ⟨rfl,rfl⟩)

/-- In particular a signed gap determines the ratio of the shifts. -/
theorem coefficient_diff_ratio {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : coefficient a - coefficient b = coefficient c - coefficient d) :
    a*d = c*b := by
  obtain ⟨hg,hl⟩ := (coefficient_pair_iff ha hd hc hb).mp (by linarith)
  rw [← Nat.gcd_mul_lcm a d,← Nat.gcd_mul_lcm c b,hg,hl]

end NumberTheory.Correlations
