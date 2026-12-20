module

public import ArithmeticDerivative.Conjectures.CollisionRates
public import ArithmeticDerivative.Runs
import ArithmeticDerivative.IntegralSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three equal values at consecutive multiples of a common gap

The length bound is unconditional. The unboundedness questions concern
the reduced index, which changing the gap alone cannot move.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {n c k : ℕ}

/-- Three consecutive multiples of a positive integer have equal derivatives. -/
structure Triple (n c : ℕ) : Prop where
  gap : 0 < c
  left : D (c * n) = D (c * (n + 1))
  right : D (c * (n + 1)) = D (c * (n + 2))

theorem triple_iff :
    Triple n c ↔ 0 < c ∧ ∃ k, EqualDrops n k ∧ D c = c * k := by
  have eq (i : ℕ) : D (c * i) = D (c * (i + 1)) ↔
      (D c : ℤ) = c * ((D i : ℤ) - D (i + 1)) := by
    rw [← Int.natCast_inj]
    exact ordinary_rule.gap_iff i c
  constructor
  · rintro ⟨hc, hl, hr⟩
    have h₁ := (eq n).mp hl
    have h₂ := (eq (n + 1)).mp hr
    have hs := mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity) (h₁.symm.trans h₂)
    rw [show n + 1 + 1 = n + 2 by rfl] at hs
    have hk : (0 : ℤ) ≤ (D n : ℤ) - D (n + 1) :=
      nonneg_of_mul_nonneg_right (h₁ ▸ Int.natCast_nonneg _) (by positivity : (0 : ℤ) < c)
    refine ⟨hc, D n - D (n + 1), ⟨by omega, by omega⟩, ?_⟩
    rw [← Int.natCast_inj, Nat.cast_mul, Nat.cast_sub (by omega)]
    exact h₁
  · rintro ⟨hc, k, ⟨hl, hr⟩, he⟩
    refine ⟨hc, (eq n).mpr ?_, (eq (n + 1)).mpr ?_⟩
    · rw [he, Nat.cast_mul, hl, Nat.cast_add, add_sub_cancel_left]
    · rw [he, Nat.cast_mul, hr, Nat.cast_add, add_sub_cancel_left]

/-- Every admissible reduced index has an explicit gap. -/
theorem EqualDrops.four_pow (h : EqualDrops n k) : Triple n (4 ^ k) := by
  refine triple_iff.mpr ⟨by positivity, k, h, ?_⟩
  have he := ordinary_rule.pow (ordinary_rule.self_pow 2) k
  change (D (4 ^ k) : ℤ) = ↑((4 : ℕ) ^ k) * (k * (D 2 : ℤ)) at he
  rw [D_prime Nat.prime_two, Nat.cast_one, mul_one] at he
  exact_mod_cast he

theorem exists_triple_iff : (∃ c, Triple n c) ↔ ∃ k, EqualDrops n k := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨_, k, hk, _⟩ := triple_iff.mp hc
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk.four_pow⟩

/-- A positive integer with integral logarithmic derivative k is a product
of exactly k prime self-powers, allowing repetitions. -/
theorem integral_slope_iff :
    0 < c ∧ D c = c * k ↔ ∃ ps : List ℕ, ps.length = k ∧
      (∀ p ∈ ps, p.Prime) ∧ c = (ps.map fun p => p ^ p).prod :=
  IntegralSlope.product_iff

theorem EqualDrops.triple_iff_product (h : EqualDrops n k) :
    Triple n c ↔ ∃ ps : List ℕ, ps.length = k ∧
      (∀ p ∈ ps, p.Prime) ∧ c = (ps.map fun p => p ^ p).prod := by
  rw [← integral_slope_iff, triple_iff]
  constructor
  · rintro ⟨hc, j, hj, he⟩
    have : j = k := Nat.add_left_cancel (hj.left.symm.trans h.left)
    exact ⟨hc, this ▸ he⟩
  · exact fun ⟨hc, he⟩ => ⟨hc, k, h, he⟩

/-- The explicit gap 4^k is the smallest possible for this reduced triple. -/
theorem EqualDrops.least_gap (h : EqualDrops n k) :
    IsLeast {c : ℕ | Triple n c} (4 ^ k) := by
  refine ⟨h.four_pow, fun c hc => ?_⟩
  obtain ⟨ps, hl, hp, he⟩ := h.triple_iff_product.mp hc
  suffices 4 ^ ps.length ≤ (ps.map fun p => p ^ p).prod by rwa [hl, ← he] at this
  clear hl he hc
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp hp
    have h₄ : 4 ≤ p ^ p := (Nat.pow_le_pow_left h₁.two_le 2).trans
      (Nat.pow_le_pow_right h₁.pos h₁.two_le)
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul h₄ (ih h₂)

theorem Triple.odd (h : Triple n c) : n % 2 = 1 := by
  obtain ⟨_, _, hd, _⟩ := triple_iff.mp h
  exact hd.odd

/-- The length bound concerns the inputs cn, c(n+1), ... . -/
theorem Triple.no_four (h : Triple n c) : D (c * (n + 2)) ≠ D (c * (n + 3)) := by
  intro he
  have h' : Triple (n + 1) c := ⟨h.gap, h.right, he⟩
  have := h.odd
  have := h'.odd
  omega

/-- The three small values are 831, 619 and 407 (OEIS A246769). -/
theorem triple_1233 : Triple 1233 (4 ^ 212) :=
  EqualDrops.four_pow ⟨by decide +kernel, by decide +kernel⟩

/-- A progression whose last derivative is one. -/
structure PrimeEnd (n : ℕ) : Prop where
  prime : (n + 2).Prime
  balance : D n + 1 = 2 * D (n + 1)

/-- An equivalent equation with the even middle input written as 2m. -/
theorem primeEnd_iff {m : ℕ} (hm : 0 < m) :
    PrimeEnd (2 * m - 1) ↔ (2 * m + 1).Prime ∧ D (2 * m - 1) = 2 * m - 1 + 4 * D m := by
  have he : D (2 * m - 1 + 1) = m + 2 * D m := by
    rw [show 2 * m - 1 + 1 = 2 * m by omega, D_prime_mul Nat.prime_two]
  have ht : 2 * m - 1 + 2 = 2 * m + 1 := by omega
  constructor
  · rintro ⟨hp, hb⟩
    exact ⟨ht ▸ hp, by omega⟩
  · rintro ⟨hp, hb⟩
    exact ⟨ht.symm ▸ hp, by omega⟩

/-- The even middle input makes the common drop at least linear. -/
theorem PrimeEnd.drops (h : PrimeEnd n) (hn : 1 < n) :
    ∃ k, EqualDrops n k ∧ n + 1 ≤ 2 * k := by
  have ht := D_prime h.prime
  have hb := h.balance
  have ho := odd_of_progression (n := n) (by omega)
  obtain ⟨m, hm⟩ : 2 ∣ n + 1 := by omega
  have hd := D_pos (show 1 < m by omega)
  have he : D (n + 1) = m + 2 * D m := by rw [hm, D_prime_mul Nat.prime_two]
  exact ⟨D (n + 1) - 1, ⟨by omega, by omega⟩, by omega⟩

theorem PrimeEnd.gap_bound (h : PrimeEnd n) (hn : 1 < n) (g : Triple n c) :
    2 ^ (n + 1) ≤ c := by
  obtain ⟨k, hk, hsize⟩ := h.drops hn
  refine (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hsize).trans ?_
  rw [pow_mul]
  exact hk.least_gap.2 g

/-- Do prime-ending progressions occur at arbitrarily large reduced indices? -/
def UnboundedPrimeEnds : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧ PrimeEnd n

/-- Can even the ratio of the drop to the reduced index be arbitrarily large? -/
def SteepPrimeEnds : Prop :=
  ∀ H : ℕ, ∃ n k : ℕ, H < n ∧ PrimeEnd n ∧ EqualDrops n k ∧ H * n < k

theorem SteepPrimeEnds.unbounded (h : SteepPrimeEnds) : UnboundedPrimeEnds := by
  intro N
  obtain ⟨n, _, hn, he, _⟩ := h N
  exact ⟨n, hn, he⟩

/-! ## A sufficient pattern of factors -/

/-- The balance equation for the factors is linear in the four primes.
No assumption that the primes are distinct is needed. -/
structure PrimePattern (a n p q r s : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hs : s.Prime
  ht : (n + 2).Prime
  left : n = 27 ^ a * (p * q)
  middle : n + 1 = 2 ^ a * (r * s)
  sum : 27 ^ a * (p + q) + 1 = 2 * 2 ^ a * (r + s) + a

namespace PrimePattern

variable {a p q r s : ℕ} (w : PrimePattern a n p q r s)

include w

theorem middle_value : 2 * D (n + 1) = a * (n + 1) + 2 * 2 ^ a * (r + s) := by
  have h₂ : 2 * D (2 ^ a) = a * 2 ^ a := by
    cases a with
    | zero => simp
    | succ j => rw [D_pow_succ, D_prime Nat.prime_two, pow_succ]; ring
  rw [w.middle, D_mul, D_mul, D_prime w.hr, D_prime w.hs]
  linear_combination r * s * h₂

theorem primeEnd : PrimeEnd n := by
  have h₂₇ : D (27 ^ a) = a * 27 ^ a := by
    cases a with
    | zero => simp
    | succ j => rw [D_pow_succ, show D 27 = 27 by decide +kernel, pow_succ]; ring
  refine ⟨w.ht, ?_⟩
  rw [w.middle_value, w.left, D_mul, D_mul, D_prime w.hp, D_prime w.hq, h₂₇]
  linear_combination w.sum

/-- A certificate for an exact drop size need only use the prime factors. -/
theorem drops (hk : 2 * (k + 1) = a * (n + 1) + 2 * 2 ^ a * (r + s)) :
    EqualDrops n k := by
  have hm := w.middle_value
  have ht := D_prime w.ht
  have hb := w.primeEnd.balance
  exact ⟨by omega, by omega⟩

theorem steep {H : ℕ} (hH : 2 * H ≤ a) (hn : 1 < n) :
    ∃ k, EqualDrops n k ∧ H * n < k := by
  obtain ⟨k, hk, _⟩ := w.primeEnd.drops hn
  have hm := w.middle_value
  have hr : 2 ≤ r + s := w.hr.two_le.trans (Nat.le_add_right _ _)
  have hv : 2 * 2 ^ a * 2 ≤ 2 * 2 ^ a * (r + s) := Nat.mul_le_mul_left _ hr
  have hz : 0 < (2 : ℕ) ^ a := by positivity
  rw [hk.right, D_prime w.ht] at hm
  have ha := Nat.mul_le_mul_right n hH
  rw [mul_assoc] at ha
  rw [mul_add a n 1, mul_one] at hm
  exact ⟨k, hk, by omega⟩

end PrimePattern

theorem steep_of_patterns (h : ∀ M : ℕ, ∃ a n p q r s : ℕ,
    M < a ∧ M < n ∧ PrimePattern a n p q r s) : SteepPrimeEnds := by
  intro H
  obtain ⟨a, n, p, q, r, s, ha, hn, w⟩ := h (2*H+1)
  obtain ⟨k, hk, hlarge⟩ := w.steep (H := H) (by omega) (by omega)
  exact ⟨n, k, by omega, w.primeEnd, hk, hlarge⟩

/-! ## A one-parameter family with a = 1 -/

namespace Cubic

def p (u : ℕ) := 54 * u + 49
def q (u : ℕ) := 4104 * u ^ 2 + 7426 * u + 3359
def r (u : ℕ) := 108 * u + 97
def s (u : ℕ) := 27702 * u ^ 2 + 50382 * u + 22907
def index (u : ℕ) := 27 * (p u * q u)

/-- Primality is the only condition on the parameter. -/
def Simultaneous (u : ℕ) : Prop :=
  (p u).Prime ∧ (q u).Prime ∧ (r u).Prime ∧ (s u).Prime ∧ (index u + 2).Prime

theorem pattern {u : ℕ} (h : Simultaneous u) :
    PrimePattern 1 (index u) (p u) (q u) (r u) (s u) := by
  obtain ⟨hp, hq, hr, hs, ht⟩ := h
  refine ⟨hp, hq, hr, hs, ht, rfl, ?_, ?_⟩ <;> simp only [index, r, s, p, q] <;> ring

theorem unbounded (h : ∀ M : ℕ, ∃ u : ℕ, M < u ∧ Simultaneous u) :
    UnboundedPrimeEnds := by
  intro M
  obtain ⟨u, hu, hprime⟩ := h M
  refine ⟨index u, ?_, (pattern hprime).primeEnd⟩
  have hb := Nat.le_mul_of_pos_right (p u) (show 0 < q u by unfold q; positivity)
  unfold index p at *
  omega

end Cubic

end ArithmeticDerivative.Collision
