module

public import NumberTheory.Distribution.Avoidance
public import ArithmeticDerivative.Distribution.Independence
public import ArithmeticDerivative.Dynamics.Preimages
public import NumberTheory.Distribution.PrimeSums

/-!
# Sifting the ordinary derivative

The finite local laws determine the density of every finite set of
exclusions. At the first power the local masses are exactly 1/p.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution

open NumberTheory.Distribution
open Finset Filter Topology

theorem intersection (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (he : ∀ p ∈ S, 0 < e p) (t : ℕ) :
    Density (fun n => ∀ p ∈ S, p^e p ∣ shift t n)
      (∏ p ∈ S, localMass p (e p)) := by
  refine (joint_density S hs e he t).congr fun n => ?_
  change (∏ p ∈ S, p^e p) ∣ shift t n ↔ _
  clear he
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have h' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc := (product_coprime h' (hs _ (mem_insert_self _ _)) h e).pow_left (e p)
    rw [prod_insert h]
    constructor
    · intro hd q hq
      rcases mem_insert.mp hq with rfl | hv
      · exact dvd_trans (dvd_mul_right _ _) hd
      exact (ih h').mp (dvd_trans (dvd_mul_left _ _) hd) q hv
    intro hd
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      ((ih h').mpr fun q hq => hd q (mem_insert_of_mem hq))

theorem sieve (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) (he : ∀ p ∈ S, 0 < e p) (t : ℕ) :
    Density (fun n => ∀ p ∈ S, ¬p^e p ∣ shift t n)
      (∏ p ∈ S, (1-localMass p (e p))) :=
  avoidance_density (P := fun p n => p^e p ∣ shift t n) (w := fun p => localMass p (e p))
    fun T h => intersection T (fun p hp => hs p (h hp)) e (fun p hp => he p (h hp)) t

theorem sieve_primes (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (t : ℕ) :
    Density (fun n => ∀ p ∈ S, ¬p ∣ shift t n) (∏ p ∈ S, (1-1/(p:ℝ))) := by
  have h := sieve S hs (fun _ => 1) (fun _ _ => by decide) t
  simp only [pow_one] at h
  convert h using 1
  exact prod_congr rfl fun p hp => by simp [localMass,Nat.div_eq_of_lt (hs p hp).one_lt]

/-- Even a fixed nonnegative affine shift has prime values with density zero. -/
theorem prime_values (t : ℕ) : Density (fun n => (D n + t*n).Prime) 0 := by
  apply density_zero_of_upper
  intro ε hε
  obtain ⟨S,hs,hl⟩ := small_product hε
  refine ⟨_,_,sieve_primes S hs t,hl,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_subset_range S
  filter_upwards [eventually_gt_atTop (M^2+1)] with n hn hprime p hp hd
  have he := (hprime.dvd_iff_eq (hs p hp).ne_one).mp hd
  change D n + t*n = p at he
  have hlt := mem_range.mp (hM hp)
  by_cases ht : t = 0
  · simp [ht] at he
    have hsq := four_mul_le_D_sq (n := n) (by rw [he]; exact (hs p hp).one_lt)
    rw [he] at hsq
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  have := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero ht)
  have : M ≤ M^2 := Nat.le_self_pow (by decide) _
  omega

end ArithmeticDerivative.Distribution
