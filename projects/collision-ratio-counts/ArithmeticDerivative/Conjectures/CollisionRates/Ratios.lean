module

public import ArithmeticDerivative.Conjectures.CollisionRates.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# How many ratios are needed?

The indices are chosen before the targets. Unused slots are allowed.
The empty set needs none, and separating by sign always suffices for a
bounded subset of the spectrum. The necessary bound comes from a single
window at tolerance one.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {I : Set ℝ} {k m K S n c : ℕ} {r ε : ℝ}

/-- All targets served by a single reduced index in the requested window. -/
def Serves (d : ℕ → ℤ) (I : Set ℝ) (m K S : ℕ) (ε : ℝ) (X n : ℕ) : Prop :=
  ∀ r ∈ I, X < n ∧ S * (n-X) < X ∧ ∃ c, RateHit d m K r ε n c

def OneRatio (d : ℕ → ℤ) (I : Set ℝ) : Prop :=
  ∀ m K S : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n, Serves d I m K S ε X n

/-- At most k indices per window, with the gap chosen after the target. -/
def Covers (d : ℕ → ℤ) (I : Set ℝ) (k : ℕ) : Prop :=
  ∀ m K S : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ N : Fin k → ℕ,
      ∀ r ∈ I, ∃ i : Fin k, X < N i ∧ S * (N i-X) < X ∧ ∃ c, RateHit d m K r ε (N i) c

/-- For any fixed pair x,y the product rule eliminates the derivative of g. -/
theorem LeibnizZ.fixed_pair (h : LeibnizZ d) (x y g : ℕ)
    (he : d (g*x) = d (g*y)) :
    ((y : ℤ) - x) * d (g*x) = g * ((y : ℤ) * d x - x * d y) := by
  calc
    _ = (y : ℤ) * d (g*x) - x * d (g*y) := by rw [← he, sub_mul]
    _ = _ := by rw [h, h g y]; ring

private noncomputable def anchor (d : ℕ → ℤ) (n : ℕ) : ℝ :=
  (((n : ℝ) + 1) * d n - (n : ℝ) * d (n+1)) / n

private theorem rate_eq (h : LeibnizZ d) (g : RateHit d m K r ε n c) :
    rate d (c*n) = anchor d n / Real.log (↑(c*n) : ℝ) := by
  have he := h.fixed_pair n (n+1) c g.equal
  rw [Nat.cast_succ, add_sub_cancel_left, one_mul] at he
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast g.gap.ne'
  unfold rate anchor
  rw [he]
  push_cast
  rw [mul_div_mul_left _ _ hc]

private theorem Covers.bound (cv : Covers d I k) (h : LeibnizZ d) :
    ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B := by
  obtain ⟨X, H⟩ := cv 1 0 1 Nat.one_pos 1 one_pos
  obtain ⟨N, hn⟩ := H X le_rfl
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |anchor d (N i)| / Real.log 2).bddAbove
  refine ⟨B+1, ?_⟩
  intro r hr
  obtain ⟨i, _, _, c, g⟩ := hn r hr
  have h2 : 2 ≤ c * N i := g.index.trans_le (Nat.le_mul_of_pos_left _ g.gap)
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ ↑(c * N i) by exact_mod_cast h2)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb : |rate d (c * N i)| ≤ B := by
    rw [rate_eq h g, abs_div, abs_of_pos (hp.trans_le hl)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hp hl).trans (hB ⟨i, rfl⟩)
  have ht := abs_sub_abs_le_abs_sub r (rate d (c * N i))
  rw [abs_sub_comm r] at ht
  linarith [g.left]

private theorem Covers.sign (cv : Covers d I 1) (h : LeibnizZ d) :
    (∀ r ∈ I, 0 ≤ r) ∨ (∀ r ∈ I, r ≤ 0) := by
  by_contra! bad
  obtain ⟨⟨r, hr, hneg⟩, s, hs, hpos⟩ := bad
  obtain ⟨X, H⟩ := cv 1 0 1 Nat.one_pos (min (-r) s) (lt_min (by linarith) hpos)
  obtain ⟨N, hn⟩ := H X le_rfl
  obtain ⟨i, _, _, c, g⟩ := hn r hr
  obtain ⟨j, _, _, b, f⟩ := hn s hs
  rw [Subsingleton.elim j i] at f
  have hn' : 1 < c * N i := g.index.trans_le (Nat.le_mul_of_pos_left _ g.gap)
  have hb : 1 < b * N i := f.index.trans_le (Nat.le_mul_of_pos_left _ f.gap)
  have a := (abs_lt.mp g.left).2.trans_le (min_le_left _ _)
  have e := (abs_sub_lt_iff.mp f.left).2.trans_le (min_le_right _ _)
  rw [rate_eq h g] at a
  rw [rate_eq h f] at e
  rcases le_total 0 (anchor d (N i)) with hp | hp
  · have hl := Real.log_pos (show (1:ℝ) < ↑(c * N i) by exact_mod_cast hn')
    linarith [div_nonneg hp hl.le]
  · have hl := Real.log_pos (show (1:ℝ) < ↑(b * N i) by exact_mod_cast hb)
    linarith [div_nonpos_of_nonpos_of_nonneg hp hl.le]

/-- A bounded nonnegative target set need not contain its limit points.
Its closure stays in the closed spectrum and in a compact interval.
Restrict the resulting witnesses to the original set, retaining the sign. -/
theorem LeibnizZ.bounded_coverage (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K S : ℕ) (hε : 0 < ε)
    (hb : ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) (hs : I ⊆ spectrum d) (h0 : ∀ r ∈ I, 0 ≤ r) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ, X < n ∧ S * (n-X) < X ∧
      ∀ r ∈ I, ∃ c : ℕ, RateHit d m K r ε n c ∧ 0 < d (c*n) := by
  obtain ⟨B, hB⟩ := hb
  have hc : closure I ⊆ Set.Icc 0 B := closure_minimal
    (fun r hr => ⟨h0 r hr, (abs_le.mp (hB r hr)).2⟩) isClosed_Icc
  have hI := isCompact_Icc.of_isClosed_subset isClosed_closure hc
  obtain ⟨X₀, H⟩ := h.compact_coverage hp ha hm K S hε hI
    (closure_minimal hs (spectrum_closed d)) (fun _ hr => (hc hr).1)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨n, hn, hw, f⟩ := H X hX
  exact ⟨n, hn, hw, fun r hr => f r (subset_closure hr)⟩

private theorem one_positive (h : LeibnizZ d) (hs : I ⊆ spectrum d)
    (hb : ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) (h0 : ∀ r ∈ I, 0 ≤ r)
    (hp : ∃ p : ℕ, 0 < p ∧ 0 < d p) : OneRatio d I := by
  obtain ⟨p, hp, ha⟩ := hp
  intro m K S hm ε hε
  obtain ⟨X₀, H⟩ := h.bounded_coverage hp ha hm K S hε hb hs h0
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨n, hn, hw, f⟩ := H X hX
  refine ⟨n, fun r hr => ?_⟩
  obtain ⟨c, g, _⟩ := f r hr
  exact ⟨hn, hw, c, g⟩

private theorem one_negative (h : LeibnizZ d) (hs : I ⊆ spectrum d)
    (hb : ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) (h0 : ∀ r ∈ I, r ≤ 0)
    (hp : ∃ p : ℕ, 0 < p ∧ 0 < (-d) p) : OneRatio d I := by
  obtain ⟨B, hB⟩ := hb
  let J := (fun r : ℝ => -r) '' I
  have hs' : J ⊆ spectrum (-d) := by
    rintro _ ⟨r, hr, rfl⟩
    exact spectrum_neg (hs hr)
  have hb' : ∀ s ∈ J, |s| ≤ B := by
    rintro _ ⟨r, hr, rfl⟩
    simpa only [abs_neg] using hB r hr
  have h0' : ∀ s ∈ J, 0 ≤ s := by
    rintro _ ⟨r, hr, rfl⟩
    exact neg_nonneg.mpr (h0 r hr)
  intro m K S hm ε hε
  obtain ⟨X₀, H⟩ := one_positive h.negate hs' ⟨B,hb'⟩ h0' hp m K S hm ε hε
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨n, hn⟩ := H X hX
  refine ⟨n, fun r hr => ?_⟩
  obtain ⟨hl, hw, c, g⟩ := hn (-r) ⟨r, hr, rfl⟩
  exact ⟨hl, hw, c, g.of_neg⟩

-- A strictly signed target forces an available derivative of that sign.
-- When zero is the only target, choose the sign from d instead.
private theorem one_side (h : LeibnizZ d) (hne : d ≠ 0) (hs : I ⊆ spectrum d)
    (hb : ∃ B : ℝ, ∀ r ∈ I, |r| ≤ B)
    (sg : (∀ r ∈ I, 0 ≤ r) ∨ (∀ r ∈ I, r ≤ 0)) : OneRatio d I := by
  by_cases pos : ∀ r ∈ I, 0 ≤ r
  · by_cases neg : ∀ r ∈ I, r ≤ 0
    · by_cases ne : I.Nonempty
      · obtain ⟨r, hr⟩ := ne
        rcases h.choose_sign hne (hs hr) with ⟨_, p⟩ | ⟨_, p⟩
        · exact one_positive h hs hb pos p
        · exact one_negative h hs hb neg p
      exact fun _ _ _ _ _ _ => ⟨0, fun _ _ => ⟨0, fun r hr => (ne ⟨r, hr⟩).elim⟩⟩
    push Not at neg
    obtain ⟨r, hr, hp⟩ := neg
    rcases h.choose_sign hne (hs hr) with ⟨_, p⟩ | ⟨hf, _⟩
    · exact one_positive h hs hb pos p
    · linarith
  have neg := sg.resolve_left pos
  push Not at pos
  obtain ⟨r, hr, hp⟩ := pos
  rcases h.choose_sign hne (hs hr) with ⟨hf, _⟩ | ⟨_, p⟩
  · linarith
  · exact one_negative h hs hb neg p

/-- Exact number of available slots needed at arbitrarily small tolerances.
Two slots suffice by taking the larger of the two window thresholds. -/
theorem LeibnizZ.covers_iff (h : LeibnizZ d) (hne : d ≠ 0) (I : Set ℝ) (k : ℕ) :
    Covers d I k ↔ I ⊆ spectrum d ∧ (∃ B : ℝ, ∀ r ∈ I, |r| ≤ B) ∧
      (k = 0 → I = ∅) ∧ (k = 1 → (∀ r ∈ I, 0 ≤ r) ∨ (∀ r ∈ I, r ≤ 0)) := by
  constructor
  · intro cv
    refine ⟨?_, cv.bound h, ?_, ?_⟩
    · intro r hr
      apply (h.collision_iff hne r).mp
      intro m K S hm ε hε
      obtain ⟨X₀, H⟩ := cv m K S hm ε hε
      refine ⟨X₀, fun X hX => ?_⟩
      obtain ⟨N, hn⟩ := H X hX
      obtain ⟨i, hl, hw, c, g⟩ := hn r hr
      exact ⟨N i, c, hl, hw, g⟩
    · rintro rfl
      obtain ⟨X, H⟩ := cv 1 0 1 Nat.one_pos 1 one_pos
      obtain ⟨N, hn⟩ := H X le_rfl
      exact Set.eq_empty_of_forall_notMem fun r hr => Fin.elim0 (hn r hr).choose
    · rintro rfl
      exact cv.sign h
  rintro ⟨hs, ⟨B, hb⟩, empty, sg⟩
  intro m K S hm ε hε
  match k with
  | 0 =>
    rw [empty rfl]
    exact ⟨0, fun _ _ => ⟨Fin.elim0, fun _ hr => hr.elim⟩⟩
  | 1 =>
    obtain ⟨X₀, H⟩ := one_side h hne hs ⟨B,hb⟩ (sg rfl) m K S hm ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨n, hn⟩ := H X hX
    exact ⟨fun _ => n, fun r hr => ⟨0, hn r hr⟩⟩
  | j+2 =>
    have half (J : Set ℝ) (hj : J ⊆ I)
        (sign : (∀ r ∈ J, 0 ≤ r) ∨ (∀ r ∈ J, r ≤ 0)) :=
      one_side h hne (hj.trans hs) ⟨B, fun r hr => hb r (hj hr)⟩ sign m K S hm ε hε
    obtain ⟨A, ha⟩ := half (I ∩ Set.Ici 0) Set.inter_subset_left (.inl fun _ hr => hr.2)
    obtain ⟨C, hc⟩ := half (I ∩ Set.Iic 0) Set.inter_subset_left (.inr fun _ hr => hr.2)
    refine ⟨max A C, fun X hX => ?_⟩
    obtain ⟨a, h₁⟩ := ha X (le_trans (le_max_left ..) hX)
    obtain ⟨b, h₂⟩ := hc X (le_trans (le_max_right ..) hX)
    refine ⟨fun i => if i.val = 0 then a else b, fun r hr => ?_⟩
    rcases le_total 0 r with hp | hp
    · exact ⟨⟨0, by omega⟩, h₁ r ⟨hr, hp⟩⟩
    · exact ⟨⟨1, by omega⟩, h₂ r ⟨hr, hp⟩⟩

end ArithmeticDerivative.Collision
