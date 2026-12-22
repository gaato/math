module

public import ArithmeticDerivative.Conjectures.Collisions.RationalLimit
public import NumberTheory.FixedPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite assignments of rational prime slopes

The induction excludes a collision as soon as the larger factor of the
reduced pair is smooth. The smaller factor and the common multiplier are
unrestricted. This asymmetric invariant deals with a vanishing coefficient
of the next prime in the collision equation.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational.Construction

open Finset Real NumberTheory.FixedPrimes NumberTheory.ConsecutivePowers

def slope (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  n.factorization.sum fun p e => e * w p

/-- At cutoff k we have chosen exactly the primes below k. -/
structure Assigned (k : ℕ) (w : ℕ → ℚ) : Prop where
  bounds : ∀ p : ℕ, p.Prime → p < k → log p ≤ (w p:ℝ) ∧ 15 * (w p:ℝ) ≤ 16 * log p
  zero : ∀ p : ℕ, k ≤ p → w p = 0

def Separated (k : ℕ) (w : ℕ → ℚ) : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → a.Coprime b → Below k b →
    a * (slope w a + slope w c) ≠ b * (slope w b + slope w c)

def insertSlope (w : ℕ → ℚ) (k : ℕ) (t : ℚ) (p : ℕ) : ℚ :=
  w p + if p = k then t else 0

variable {k n p a b c : ℕ} {w : ℕ → ℚ} {t : ℚ}

theorem slope_add (w : ℕ → ℚ) : AdditiveSlope (slope w) := by
  intro x y hx hy
  unfold slope
  rw [Nat.factorization_mul hx.ne' hy.ne']
  exact Finsupp.sum_add_index' (by simp) (by intros; rw [Nat.cast_add,add_mul])

theorem slope_prime (w : ℕ → ℚ) (hp : p.Prime) : slope w p = w p := by
  simp [slope,hp.factorization]

theorem slope_eq (w : ℕ → ℚ) (n : ℕ) :
    slope w n = ∑ p ∈ n.primeFactors, n.factorization p * w p := by
  simp only [slope,Finsupp.sum,Nat.support_factorization]

theorem slope_insert (w : ℕ → ℚ) (k n : ℕ) (t : ℚ) :
    slope (insertSlope w k t) n = slope w n + n.factorization k * t := by
  simp only [slope,Finsupp.sum,insertSlope,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hk)]

theorem Assigned.insert (hw : Assigned k w)
    (ht : log k ≤ (t:ℝ) ∧ 15 * (t:ℝ) ≤ 16 * log k) : Assigned (k+1) (insertSlope w k t) := by
  constructor
  · intro p hp hpk
    by_cases he : p = k
    · subst p
      simpa [insertSlope,hw.zero _ le_rfl] using ht
    simpa [insertSlope,he] using hw.bounds p hp (by omega)
  · intro p hp
    simp [insertSlope,hw.zero p (by omega),show p ≠ k by omega]

theorem Assigned.nonneg (hw : Assigned k w) (n : ℕ) : 0 ≤ slope w n := by
  rw [slope_eq]
  refine sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) ?_
  rcases lt_or_ge p k with h|h
  · exact (Rat.cast_nonneg (K := ℝ)).mp ((log_natCast_nonneg p).trans
      (hw.bounds _ (Nat.prime_of_mem_primeFactors hp) h).1)
  exact (hw.zero p h).ge

theorem Assigned.smooth (hw : Assigned k w) (hn : Below k n) :
    log n ≤ (slope w n:ℝ) ∧ 15 * (slope w n:ℝ) ≤ 16 * log n := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    slope_eq,Rat.cast_sum,mul_sum,mul_sum]
  have h (p) (hp : p ∈ n.primeFactors) :=
    hw.bounds p (Nat.prime_of_mem_primeFactors hp)
      (hn _ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  constructor
  · refine sum_le_sum fun p hp => ?_
    rw [Rat.cast_mul,Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (h p hp).1 (Nat.cast_nonneg _)
  · refine sum_le_sum fun p hp => ?_
    rw [Rat.cast_mul,Rat.cast_natCast,mul_left_comm,mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (h p hp).2 (Nat.cast_nonneg _)

theorem Assigned.rough (hw : Assigned k w) (hn : Rough k n) : slope w n = 0 := by
  rw [slope_eq]
  refine sum_eq_zero fun p hp => ?_
  rw [hw.zero p (hn _ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)),
    mul_zero]

/-- Split n as a smooth part and a rough cofactor. Only the former carries weight. -/
theorem Assigned.split (hw : Assigned k w) (hn : 0 < n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ n = u*v ∧ Below k u ∧
      15 * (slope w n:ℝ) ≤ 16 * log u := by
  obtain ⟨u,v,hu,hv,he,hs,hr⟩ := decompose k hn
  refine ⟨u,v,hu,hv,he,hs,?_⟩
  rw [he,slope_add w _ _ hu hv,hw.rough hr,add_zero]
  exact (hw.smooth hs).2

/-- A denominator for every value of the finite assignment. -/
def Clears (Q : ℕ) (w : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, (Q:ℚ) * slope w n = m

theorem Assigned.clears (hw : Assigned k w) :
    ∃ Q : ℕ, 0 < Q ∧ Clears Q w := by
  let Q := ∏ p ∈ range k, (w p).den
  have hQ : 0 < Q := prod_pos fun _ _ => Rat.den_pos _
  have hq (n : ℕ) : ∃ z : ℤ, (Q:ℚ)*slope w n = z := by
    induction n using Nat.recOnMul with
    | zero => exact ⟨0,by simp [slope]⟩
    | one => exact ⟨0,by simp [slope]⟩
    | prime p hp =>
      rw [slope_prime w hp]
      rcases lt_or_ge p k with hh|hh
      · obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun p => (w p).den) (mem_range.mpr hh)
        exact ⟨t * (w p).num,by
          change Q = (w p).den*t at ht
          rw [ht,Nat.cast_mul,mul_comm _ (t:ℚ),mul_assoc,Rat.den_mul_eq_num]
          push_cast
          rfl⟩
      · exact ⟨0,by simp [hw.zero p hh]⟩
    | mul a b ia ib =>
      by_cases ha : a = 0
      · exact ⟨0,by simp [ha,slope]⟩
      by_cases hb : b = 0
      · exact ⟨0,by simp [hb,slope]⟩
      obtain ⟨x,hx⟩ := ia
      obtain ⟨y,hy⟩ := ib
      exact ⟨x+y,by rw [slope_add w _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb),
        mul_add,hx,hy,Int.cast_add]⟩
  refine ⟨Q,hQ,fun n => ?_⟩
  obtain ⟨z,hz⟩ := hq n
  have h : (0:ℚ) ≤ z := hz ▸ mul_nonneg (Nat.cast_nonneg _) (hw.nonneg n)
  exact ⟨z.toNat,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg
    (show 0 ≤ z by exact_mod_cast h)).symm)⟩

theorem Clears.insert {Q M : ℕ} (hw : Clears Q w) {j : ℕ}
    (ht : (Q:ℚ)*M*t = j) : Clears (Q*M) (insertSlope w k t) := by
  intro n
  obtain ⟨x,hx⟩ := hw n
  refine ⟨M*x + n.factorization k*j,?_⟩
  rw [slope_insert,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← hx,← ht]
  ring

/-- For a fixed collision equation the new prime slope is unique. If the
coefficient vanished then k would not divide b and the old equation would
already be a forbidden collision. -/
theorem Separated.unique (hs : Separated k w) (hk : k.Prime)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : Below (k+1) b)
    {s : ℚ} {u : ℕ} {v : ℚ} (hu : c.factorization k = u) (hv : slope w c = v)
    (he : a * (slope (insertSlope w k t) a + slope (insertSlope w k t) c) =
      b * (slope (insertSlope w k t) b + slope (insertSlope w k t) c))
    (he' : a * (slope (insertSlope w k s) a + (v + u*s)) =
      b * (slope (insertSlope w k s) b + (v + u*s))) : t = s := by
  subst u v
  simp only [slope_insert] at he he'
  let coeff : ℚ := (a:ℚ)*(a.factorization k + (c.factorization k:ℚ)) -
    b*(b.factorization k + (c.factorization k:ℚ))
  have hz : coeff ≠ 0 := by
    intro hz
    have hkb : ¬ k ∣ b := by
      intro hd
      have hka : ¬ k ∣ a := fun h => hk.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hd)
      have hp : 0 < b.factorization k :=
        Nat.pos_of_ne_zero (by simp [hk,hk.ne_one,hd,(ha.trans hab).ne'])
      unfold coeff at hz
      rw [Nat.factorization_eq_zero_of_not_dvd hka,Nat.cast_zero,zero_add] at hz
      have hl : (a:ℚ) ≤ b := by exact_mod_cast hab.le
      have hpos : (0:ℚ) < b * (b.factorization k:ℚ) := by
        have := ha.trans hab
        positivity
      linarith only [hz,hpos,
        mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℚ) (c.factorization k))]
    have hb' : Below k b := by
      intro p hp hd
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (hb p hp hd)) (fun he => hkb (he ▸ hd))
    apply hs a b c ha hab hc hb'
    unfold coeff at hz
    linear_combination he - t * hz
  apply mul_left_cancel₀ hz
  unfold coeff
  linear_combination he - he'

end ArithmeticDerivative.Collision.Rational.Construction
