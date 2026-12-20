module

public import ArithmeticDerivative.Conjectures.CollisionRates.Limits
public import ArithmeticDerivative.Conjectures.CollisionRates.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth rates at collisions

For nonzero derivatives, collision_iff characterizes all rates. A compact
part of one sign admits a common reduced input by compact_coverage.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {m n c K p : ℕ} {r s ε : ℝ}

/-- A uniform threshold for all targets in a compact part of the nonnegative
spectrum. The gap can be shared by all good drops of the same size. -/
theorem LeibnizZ.compact_same_drop (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K : ℕ) (hε : 0 < ε)
    {I : Set ℝ} (hI : IsCompact I) (hs : I ⊆ spectrum d) (h0 : ∀ r ∈ I, 0 ≤ r) :
    ∃ T : ℕ, ∀ n : ℕ, GoodDrop d n T → ∀ r ∈ I, ∃ c : ℕ, ∀ i : ℕ,
      GoodDrop d i T → dropAt d i = dropAt d n → RateHit d m K r ε i c ∧ 0 < d (c*i) := by
  let A := {x : ℕ // 1 < x ∧ 0 < d x}
  let U (a : A) := Metric.ball (rate d a.val) (ε/2)
  have hε' : 0 < ε/2 := by positivity
  have hcover : I ⊆ ⋃ a : A, U a := by
    intro r hr
    obtain ⟨x, hx, hd, he⟩ := h.approx_positive hp ha (hs hr) (h0 r hr) hε'
    exact Set.mem_iUnion.mpr ⟨⟨x, hx, hd⟩, by
      change dist r (rate d x) < ε/2
      rwa [dist_comm, Real.dist_eq]⟩
  obtain ⟨s, hs'⟩ := hI.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  -- Each of these finitely many centers has its own drop threshold. Take
  -- one bound for all of them before choosing n. The two ε/2 errors come
  -- from approximating the center by a collision and the target by the center.
  let P (a : A) (k : ℕ) := ∀ n : ℕ, GoodDrop d n k →
    ∃ c : ℕ, ∀ i : ℕ, GoodDrop d i k → dropAt d i = dropAt d n →
      RateHit d m K (rate d a.val) (ε/2) i c ∧ 0 < d (c*i)
  have hc (a : A) (_ : a ∈ (s : Set A)) : ∃ j : ℕ, ∀ k : ℕ, j < k → P a k := by
    obtain ⟨j, hj⟩ := h.hit_same_drop (lt_trans Nat.zero_lt_one a.property.1)
      a.property.2 hm K hε'
    refine ⟨j, fun _ hk n g => ?_⟩
    obtain ⟨c, hgap⟩ := hj n (g.mono hk.le)
    exact ⟨c, fun i gi => hgap i (gi.mono hk.le)⟩
  obtain ⟨j, hj⟩ := uniform_threshold s.finite_toSet hc
  refine ⟨j+1, fun n g r hr => ?_⟩
  obtain ⟨a, ha', hu⟩ := Set.mem_iUnion₂.mp (hs' hr)
  obtain ⟨c, hgap⟩ := hj a ha' (j+1) (by omega) n g
  refine ⟨c, fun i gi hi => ?_⟩
  obtain ⟨hg, hc'⟩ := hgap i gi hi
  exact ⟨hg.move (by rw [← Real.dist_eq]; exact hu), hc'⟩

/-- One reduced pair n, n+1 simultaneously serves every target in a compact
part of the nonnegative spectrum. The gap may depend on the target. -/
theorem LeibnizZ.compact_coverage (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K S : ℕ) (hε : 0 < ε)
    {I : Set ℝ} (hI : IsCompact I) (hs : I ⊆ spectrum d) (h0 : ∀ r ∈ I, 0 ≤ r) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ, X < n ∧ S * (n-X) < X ∧
      ∀ r ∈ I, ∃ c : ℕ, RateHit d m K r ε n c ∧ 0 < d (c*n) := by
  obtain ⟨T, hT⟩ := h.compact_same_drop hp ha hm K hε hI hs h0
  obtain ⟨X₀, hX₀⟩ := h.dense_drops hp ha S T
  refine ⟨X₀, ?_⟩
  intro X hX
  obtain ⟨n, hn, hn', g⟩ := hX₀ X hX
  refine ⟨n, hn, hn', ?_⟩
  intro r hr
  obtain ⟨c, hgap⟩ := hT n g r hr
  exact ⟨c, hgap n g rfl⟩

theorem mem_of_approx {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ spectrum d, |s - r| < ε) : r ∈ spectrum d := by
  rw [← (spectrum_closed d).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs, ht⟩ := h ε hε
  exact ⟨s, hs, by rw [dist_comm, Real.dist_eq]; exact ht⟩

/-- A target can be reached to any precision, at every sufficiently large
multiplicative scale for the reduced smaller input. -/
def HasRate (d : ℕ → ℤ) (r : ℝ) : Prop :=
  ∀ m K S : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n c : ℕ, X < n ∧ S * (n-X) < X ∧
      RateHit d m K r ε n c

private theorem positive_rate (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hr : r ∈ spectrum d) (h0 : 0 ≤ r) : HasRate d r := by
  intro m K S hm ε hε
  obtain ⟨X₀, hX₀⟩ := h.compact_coverage hp ha hm K S hε
    (isCompact_singleton (x := r)) (Set.singleton_subset_iff.mpr hr)
    (by simpa using h0)
  refine ⟨X₀, ?_⟩
  intro X hX
  obtain ⟨n, hn, hn', H⟩ := hX₀ X hX
  obtain ⟨c, hc, _⟩ := H r rfl
  exact ⟨n, c, hn, hn', hc⟩

/-- The collision restriction preserves the entire closed interval of rates,
for every nonzero integer-valued derivative. -/
theorem LeibnizZ.collision_iff (h : LeibnizZ d) (hne : d ≠ 0) (r : ℝ) :
    HasRate d r ↔ r ∈ spectrum d := by
  constructor
  · intro hit
    apply mem_of_approx
    intro ε hε
    obtain ⟨X₀, hX₀⟩ := hit 1 0 1 Nat.one_pos ε hε
    obtain ⟨n, c, _, _, g⟩ := hX₀ X₀ le_rfl
    have hn : 1 < c*n := g.index.trans_le (Nat.le_mul_of_pos_left _ g.gap)
    exact ⟨_, h.rate_mem hn, g.left⟩
  intro hr
  rcases h.choose_sign hne hr with ⟨h0, x, hx, hd⟩ | ⟨h0, x, hx, hd⟩
  · exact positive_rate h hx hd hr h0
  have neg := positive_rate h.negate hx hd (spectrum_neg hr) h0
  intro m K S hm ε hε
  obtain ⟨X₀, hX₀⟩ := neg m K S hm ε hε
  refine ⟨X₀, ?_⟩
  intro X hX
  obtain ⟨n, c, hn, hn', g⟩ := hX₀ X hX
  exact ⟨n, c, hn, hn', g.of_neg⟩

end ArithmeticDerivative.Collision
