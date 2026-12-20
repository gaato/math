module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Necessary
public import ArithmeticDerivative.Conjectures.CollisionEdge.Separation

/-!
# Three necessary inequalities for the joint second-order limits
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology Edge

variable {m : ℕ → ℕ} {x y : ℝ}

/-- The necessary conditions, including the separate upper bound on
the difference that uses gap = gcd. -/
theorem EdgeLimit.mem (h : EdgeLimit m x y) (budget : Height.PairBudget) : EdgeRegion x y := by
  obtain ⟨a,b,s,hl,hr⟩ := h
  have hab (i) := And.intro (s.1 i).1 (s.1 i).2.1
  have hp (i) : 0 < a i ∧ a i < b i ∧ D (a i) = D (b i) := by
    obtain ⟨ha,hb,_,_,_,he⟩ := s.1 i
    exact ⟨zero_lt_one.trans ha,hb,by exact_mod_cast he⟩
  have hb := tendsto_atTop_mono (fun i => (hab i).2.le) s.2.1
  have ht := change_loglog s.2.1 hab s.2.2.1 hl
  refine ⟨?_,?_,supporting_line budget hp hb (fun _ => le_rfl) ht hr⟩
  · apply le_of_tendsto_of_tendsto ht hr
    filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 0)] with i hi
    exact div_le_div_of_nonneg_right (order (hp i).1 (hp i).2.1 (hp i).2.2) hi
  · have hu := product_limit s.2.1 (fun i => ⟨(hab i).1,(hp i).2⟩) s.2.2.1 hl hr
    apply le_of_tendsto hu
    filter_upwards [(loglog_top hb).eventually (eventually_ge_atTop 1)] with i hi
    exact product_le (hp i).1 (hp i).2.1 (s.1 i).2.2.2.1 (hp i).2.2 hi

end ArithmeticDerivative.Collision.Ordinary
