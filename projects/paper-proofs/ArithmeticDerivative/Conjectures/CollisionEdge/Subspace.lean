module

public import ArithmeticDerivative.Conjectures.CollisionEdge
public import ArithmeticDerivative.Concentration.CollisionDistance.SmallPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Collision edge via the two-variable p-adic Subspace Theorem

Only primitive points in the positive cone and the forms Y, Y-X at
infinity and X, Y at small primes are needed. The external theorem is
an explicit hypothesis. The equivalence below identifies its precise
strength for the fixed-prime estimate used by the collision argument.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Subspace

open Real Filter Topology NumberTheory.FixedPrimes

/-- The reciprocal of the product of |n|ₚ over primes p < k for n > 0. -/
def part (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· < k), p ^ n.factorization p

private theorem part_dvd (k : ℕ) {n : ℕ} (hn : 0 < n) : part k n ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p)
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm.dvd

private theorem part_below (k n : ℕ) : Below k (part k n) := by
  intro p hp hd
  unfold part at hd
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hq,hlt⟩ := Finset.mem_filter.mp hq
  rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp
    (hp.dvd_of_dvd_pow h)]

private theorem le_part {k u n : ℕ} (hn : 0 < n) (hd : u ∣ n) (hu : Below k u) :
    u ≤ part k n := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  apply Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (part_dvd k hn) hn)
  apply (Nat.prod_primeFactors_pow_factorization hp.ne').dvd.trans
  refine (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ n.factorization p)
    (fun p _ => pow_dvd_pow p ((Nat.factorization_le_iff_dvd hp.ne' hn.ne').mpr hd p))).trans ?_
  apply Finset.prod_dvd_prod_of_subset
  intro p h
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h₁,h₂.trans hd,hn.ne'⟩,hu p h₁ h₂⟩

/-- Primitive exceptional points for the specified forms. Each rational
line contains at most one primitive point in this cone. -/
def ExceptionalFinite : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ S : Finset (ℕ × ℕ), ∀ x y : ℕ,
    0 < x → x < y → x.Coprime y →
    (y : ℝ) * ↑(y-x : ℕ) / ((part k x : ℝ) * part k y) < (y : ℝ) ^ (-η) →
    (x,y) ∈ S

private theorem exceptional_iff (k : ℕ) (η : ℝ) {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    (y : ℝ) * ↑(y-x : ℕ) / ((part k x : ℝ) * part k y) < (y : ℝ) ^ (-η) ↔
      (1+η)*log y + log ↑(y-x : ℕ) < log (part k x) + log (part k y) := by
  have hy := hx.trans hxy
  have hd := Nat.sub_pos_of_lt hxy
  have hu := Nat.pos_of_dvd_of_pos (part_dvd k hx) hx
  have hv := Nat.pos_of_dvd_of_pos (part_dvd k hy) hy
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem exceptionalFinite_iff : ExceptionalFinite ↔ Bound := by
  constructor
  · intro h k η hη
    obtain ⟨S,hS⟩ := h k η hη
    filter_upwards [eventually_gt_atTop (S.sup Prod.snd)] with y hy
    intro x hx hxy hc u v hu hv h₁ h₂
    have hp := hx.trans hxy
    refine (add_le_add (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hu hx))
      (Nat.cast_le.mpr (le_part hx hu h₁))) (log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hv hp)) (Nat.cast_le.mpr (le_part hp hv h₂)))).trans ?_
    by_contra! he
    exact hy.not_ge (Finset.le_sup (f := Prod.snd)
      (hS x y hx hxy hc ((exceptional_iff k η hx hxy).mpr he)))
  intro h k η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h k η hη)
  refine ⟨Finset.range N ×ˢ Finset.range N,?_⟩
  intro x y hx hxy hc he
  have hy : y < N := by
    by_contra! hn
    exact ((exceptional_iff k η hx hxy).mp he).not_ge
      (hN y hn x hx hxy hc _ _ (part_dvd k hx) (part_dvd k (hx.trans hxy))
        (part_below k x) (part_below k y))
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hxy.trans hy),Finset.mem_range.mpr hy⟩

theorem pair_budget (h : ExceptionalFinite) : Height.PairBudget :=
  budget_of_fixed_primes (exceptionalFinite_iff.mp h)

theorem edge_iff (h : ExceptionalFinite) {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) (x y : ℝ) :
    EdgeLimit m x y ↔
      x ≤ y ∧ y - x ≤ topRate ∧ log 27 * topRate ≤ log 4 * x + log 27 * y :=
  Collision.Ordinary.edge_iff (pair_budget h) hm x y

theorem right_edge_iff (h : ExceptionalFinite) (y : ℝ) :
    (∃ a b : ℕ → ℕ, (∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i)) ∧
      Tendsto b atTop atTop ∧ Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) ↔
      topRate - coprimeBound ≤ y :=
  Collision.Ordinary.right_edge_iff (pair_budget h) y

/-- At the sharp right endpoint the difference and the common power
of two have the same size on the log log scale, with no gcd assumption. -/
theorem corner_gaps (h : ExceptionalFinite) {a b : ℕ → ℕ}
    (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 (topRate - coprimeBound))) :
    Tendsto (fun i => relativeScale (a i) (b i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (log (b i) - log ↑(b i-a i : ℕ)) / log (log (b i))) atTop (𝓝 1) ∧
    Tendsto (fun i => (log (b i) - log ↑(ordProj[2] ((a i).gcd (b i)) : ℕ)) /
      log (log (b i))) atTop (𝓝 1) := by
  have hd (i) : ordProj[2] ((a i).gcd (b i)) ≤ b i-a i := by
    obtain ⟨_,h₁,h₂,_⟩ := gap_sandwich (hp i).1 (hp i).2.1 (hp i).2.2
    exact h₁.trans h₂
  exact ⟨Edge.corner_scale (pair_budget h) hp hb hy,
    Edge.corner_size (pair_budget h) hp hb hy (fun i => ⟨hd i,le_rfl⟩),
    Edge.corner_size (pair_budget h) hp hb hy (fun i => ⟨le_rfl,hd i⟩)⟩

end ArithmeticDerivative.Collision.Ordinary.Subspace
