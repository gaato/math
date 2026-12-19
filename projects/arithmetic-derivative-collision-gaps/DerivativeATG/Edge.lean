module

public import ArithmeticDerivative.Conjectures.CollisionEdge
public import DerivativeATG.Radical

/-!
# The second-order boundary for ordinary derivative collisions

The height input is supplied by the optional radical inequality.
-/

@[expose] public section
namespace ArithmeticDerivative.ATG

open Real Filter Topology Collision.Ordinary

theorem pair_budget : ArithmeticDerivative.Height.PairBudget :=
  ArithmeticDerivative.Height.pairBudget_of_radical radical_bound

theorem edge_iff {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) (x y : ℝ) :
    EdgeLimit m x y ↔
      x ≤ y ∧ y - x ≤ topRate ∧ log 27 * topRate ≤ log 4 * x + log 27 * y :=
  Collision.Ordinary.edge_iff pair_budget hm x y

theorem right_edge_iff (y : ℝ) :
    (∃ a b : ℕ → ℕ, (∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i)) ∧
      Tendsto b atTop atTop ∧ Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) ↔
      topRate - coprimeBound ≤ y :=
  Collision.Ordinary.right_edge_iff pair_budget y

/-- At the sharp right endpoint the difference and the common power
of two have the same size on the log log scale, with no gcd assumption. -/
theorem corner_gaps {a b : ℕ → ℕ}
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
  exact ⟨Edge.corner_scale pair_budget hp hb hy,
    Edge.corner_size pair_budget hp hb hy (fun i => ⟨hd i,le_rfl⟩),
    Edge.corner_size pair_budget hp hb hy (fun i => ⟨le_rfl,hd i⟩)⟩

end ArithmeticDerivative.ATG
