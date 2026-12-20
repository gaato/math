module

public import ArithmeticDerivative.Conjectures.CollisionRates.Gaps
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locating the reduced input and treating every residue

The limiting-rate theorem needs only a sequence of good drops. For
uniform results we locate them in short multiplicative intervals and
treat all residue classes with a single threshold.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

/-- One fixed base works on all sufficiently fine multiplicative scales.
The threshold on the exponent may depend on the leading multiplier. -/
theorem LeibnizZ.drop_windows (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ u : ℕ, 1 < u ∧ ∀ T : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ K : ℕ, ∀ k : ℕ, K < k → ∃ n : ℕ,
        M * u ^ k ≤ n ∧ n < (M + 1) * u ^ k ∧ GoodDrop d n T := by
  obtain ⟨u, hu, H⟩ := h.steep_windows hp ha
  refine ⟨u, hu, fun T => ?_⟩
  obtain ⟨M₀, hM₀⟩ := H T
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨K, hK⟩ := hM₀ M hM
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨n, hlo, hhi, g⟩ := hK k hk
  exact ⟨n, hlo, hhi, g.good⟩

variable {p : ℕ}

/-- A single bound suffices for a finite set of conditions. -/
theorem uniform_threshold {α : Type} {s : Set α} (hs : s.Finite)
    {P : α → ℕ → Prop} (h : ∀ i ∈ s, ∃ K : ℕ, ∀ k : ℕ, K < k → P i k) :
    ∃ K : ℕ, ∀ i ∈ s, ∀ k : ℕ, K < k → P i k := by
  classical
  have hb (i : α) : ∃ K : ℕ, ∀ k : ℕ, K < k → i ∈ s → P i k := by
    by_cases hi : i ∈ s
    · obtain ⟨K, hK⟩ := h i hi
      exact ⟨K, fun k hk _ => hK k hk⟩
    · exact ⟨0, fun _ _ he => False.elim (hi he)⟩
  choose B hB using hb
  obtain ⟨K, hK⟩ := (hs.image B).bddAbove
  exact ⟨K, fun i hi k hk => hB i k (lt_of_le_of_lt (hK ⟨i, hi, rfl⟩) hk) hi⟩

/-- Every sufficiently large interval of a fixed positive relative width
contains a large positive-starting drop, for any prescribed quality. -/
theorem LeibnizZ.dense_drops (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (S T : ℕ) : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ,
      X < n ∧ S * (n-X) < X ∧ GoodDrop d n T := by
  obtain ⟨u, hu, hw⟩ := h.drop_windows hp ha
  obtain ⟨M₀, hM₀⟩ := hw T
  -- Choose k so Q*u^k ≤ X < Q*u^(k+1). The next full window starts at
  -- M*u^k with Q ≤ M ≤ Q*u, so only finitely many thresholds are needed.
  -- Its far end is at most 2*u^k past X, which explains the choice Q > 2*S.
  let Q := M₀ + 2 * S + 1
  have hQ : 0 < Q := by omega
  obtain ⟨K, hK⟩ := uniform_threshold (Set.finite_Icc Q (Q*u))
    (P := fun M k => ∃ n : ℕ, M * u ^ k ≤ n ∧ n < (M+1)*u^k ∧ GoodDrop d n T)
    (fun M hM => hM₀ M (by have := hM.1; omega))
  refine ⟨u ^ (K+1) * Q, ?_⟩
  intro X hX
  have hu' : 0 < u := by omega
  have hmin : u ^ (K+1) ≤ X / Q := (Nat.le_div_iff_mul_le hQ).mpr hX
  let k := Nat.log u (X / Q)
  have hk : K < k := Nat.le_log_of_pow_le hu hmin
  have hq : 0 < u ^ k := by positivity
  have hlow : Q * u ^ k ≤ X := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le hQ]
    exact Nat.pow_log_le_self u (by have := (show 0 < u ^ (K+1) by positivity).trans_le hmin; omega)
  have hhigh : X < (Q * u) * u ^ k := by
    have hg : X / Q < u ^ (k+1) := Nat.lt_pow_succ_log_self hu _
    rw [Nat.div_lt_iff_lt_mul hQ, pow_succ] at hg
    convert hg using 1
    ring
  let M := X / (u ^ k) + 1
  have hm : M ∈ Set.Icc Q (Q*u) :=
    ⟨Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr hlow),
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hq).mpr hhigh)⟩
  obtain ⟨n, hn, hn', g⟩ := hK M hm k hk
  have hnx : X < n := by
    refine lt_of_lt_of_le ?_ hn
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hq
  have hsize : n - X ≤ 2 * u ^ k := by
    unfold M at hn'
    rw [add_mul, add_mul, one_mul] at hn'
    have := Nat.div_mul_le_self X (u ^ k)
    omega
  refine ⟨n, hnx, ?_, g⟩
  calc
    S * (n-X) ≤ S * (2 * u ^ k) := Nat.mul_le_mul_left _ hsize
    _ = (2 * S) * u ^ k := by ring
    _ < Q * u ^ k := Nat.mul_lt_mul_of_pos_right (by omega) hq
    _ ≤ X := hlow

variable {m : ℕ}

/-- One gap serves all good drops of the same size. For a fixed seed,
the size of the drop uniquely determines the geometric exponent. -/
theorem LeibnizZ.hit_same_drop (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n : ℕ, GoodDrop d n T → ∃ c : ℕ, ∀ i : ℕ, GoodDrop d i T →
      dropAt d i = dropAt d n → RateHit d m K (rate d p) ε i c ∧ 0 < d (c*i) := by
  let P (r : ℤ) (k : ℕ) := ∀ n : ℕ, GoodDrop d n k → dropAt d n % d p = r →
    ∃ c : ℕ, ∀ i : ℕ, GoodDrop d i k → dropAt d i = dropAt d n →
      RateHit d m K (rate d p) ε i c ∧ 0 < d (c*i)
  have hb (r : ℤ) (_ : r ∈ Set.Ico 0 (d p)) : ∃ K : ℕ, ∀ k : ℕ, K < k → P r k := by
    -- Fix one seed for this whole residue class. Its error term E in
    -- from_seed is then fixed before we ask how large the drop must be.
    by_cases hr : ∃ x : ℕ, 0 < x ∧ dropAt d x % d p = r
    · obtain ⟨x, hx, hxr⟩ := hr
      obtain ⟨w, z, hw, hwz, hz⟩ := h.seed ha hx
      obtain ⟨T, hT⟩ := h.from_seed hp ha hw hwz hm K 0 hε
      have exponent {i j : ℕ} (g : RateHit d m K (rate d p) ε i (geometricGap d p w m j)) :
          z + (↑(d p).toNat : ℤ) * d m + j * d p = dropAt d i := by
        have he := h.mul (h.mul hwz (h.pow (h.self_pow m) (d p).toNat))
          (h.pow (h.self_pow p) j)
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr g.gap.ne')
          (he.symm.trans ((h.gap_iff i _).mp g.equal))
      refine ⟨T, ?_⟩
      intro k hk n g hn
      have hmod := hn.trans (hz.trans hxr).symm
      obtain ⟨j, _, hj⟩ := hT n (g.mono hk.le) hmod
      refine ⟨geometricGap d p w m j, ?_⟩
      intro i gi hi
      obtain ⟨l, _, hl⟩ := hT i (gi.mono hk.le) (by rw [hi, hmod])
      have he := (exponent hl.1).trans (hi.trans (exponent hj.1).symm)
      obtain rfl : l = j := Int.natCast_inj.mp (mul_right_cancel₀ ha.ne' (add_left_cancel he))
      exact hl
    · refine ⟨0, ?_⟩
      intro k _ n g hn
      exact False.elim (hr ⟨n, lt_of_le_of_lt (Nat.zero_le k) g.index, hn⟩)
  obtain ⟨T, hT⟩ := uniform_threshold (Set.finite_Ico 0 (d p)) hb
  refine ⟨T+1, fun n g => ?_⟩
  exact hT (dropAt d n % d p) ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩
    (T+1) (by omega) n g rfl

end ArithmeticDerivative.Collision
