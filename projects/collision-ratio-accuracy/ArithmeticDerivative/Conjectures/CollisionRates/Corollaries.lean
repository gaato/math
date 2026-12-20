module

public import ArithmeticDerivative.Conjectures.CollisionRates.Coverage

/-!
# Consequences of the collision construction

Every sufficiently good drop realizes the anchor rate to prescribed
accuracy. Every unrestricted limiting rate persists on close pairs.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {p m : ℕ} {r : ℝ}

theorem LeibnizZ.good_drop (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p)
    (T : ℕ) : ∃ n : ℕ, GoodDrop d n T := by
  obtain ⟨n, g⟩ := h.steep_drop hp ha T
  exact ⟨n, g.good⟩

/-- Unlike the fixed-seed assertion, this statement covers every good drop.
There are only finitely many residue classes, hence a uniform threshold. -/
theorem LeibnizZ.hit_anchor (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n : ℕ, GoodDrop d n T → ∃ c : ℕ, RateHit d m K (rate d p) ε n c ∧ 0 < d (c*n) := by
  obtain ⟨T, hT⟩ := h.hit_same_drop hp ha hm K hε
  refine ⟨T, fun n g => ?_⟩
  obtain ⟨c, hc⟩ := hT n g
  exact ⟨c, hc n g rfl⟩

open Filter Topology

/-- A common limit along pairs of distinct inputs with equal outputs.
Their ratio tends to one while the common value dominates both inputs. -/
def PairedLimit (d : ℕ → ℤ) (m : ℕ) (r : ℝ) : Prop :=
  ∃ a b : ℕ → ℕ,
    (∀ i, 1 < a i ∧ a i < b i ∧ m ∣ b i - a i ∧ d (a i) = d (b i)) ∧
    Tendsto a atTop atTop ∧
    Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1) ∧
    Tendsto (fun i => |(d (a i) : ℝ)| / b i) atTop atTop ∧
    Tendsto (fun i => rate d (a i)) atTop (𝓝 r) ∧
    Tendsto (fun i => rate d (b i)) atTop (𝓝 r)

/-- The limiting rates at collisions form the closed interval spanned by the prime rates. -/
theorem LeibnizZ.limit_iff (h : LeibnizZ d) (hne : d ≠ 0) (hm : 0 < m) (r : ℝ) :
    PairedLimit d m r ↔ r ∈ spectrum d := by
  constructor
  · rintro ⟨a, _, ha, _, _, _, hleft, _⟩
    exact (spectrum_closed d).mem_of_tendsto hleft
      (Eventually.of_forall fun i => h.rate_mem (ha i).1)
  · intro hr
    obtain ⟨a, b, pairs, limits⟩ :=
      (h.variable_gap_iff hne (m := fun _ => m) (fun _ => hm) r).mpr hr
    refine ⟨a, b, ?_, limits⟩
    intro i
    obtain ⟨ha, hab, hd, _, _, he⟩ := pairs i
    exact ⟨ha, hab, hd, he⟩

/-- Every limit along unrestricted inputs persists on collisions. -/
theorem LeibnizZ.transfer_limit (h : LeibnizZ d) (hne : d ≠ 0) (hm : 0 < m)
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hr : Tendsto (fun i => rate d (x i)) atTop (𝓝 r)) : PairedLimit d m r := by
  apply (h.limit_iff hne hm r).mpr
  apply (spectrum_closed d).mem_of_tendsto hr
  exact (hx.eventually (eventually_gt_atTop 1)).mono fun _ hi => h.rate_mem hi

end ArithmeticDerivative.Collision
