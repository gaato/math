module

public import ArithmeticDerivative.Concentration.Windows.Frequencies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All subsequential limits at the natural scale are atomic
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical

variable {m : ℕ} {a t : ℝ} {X k : ℕ → ℕ}

theorem stable_subsequence (m : ℕ) (ha : topRate < a) (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      StablePowers k ∧ ∃ t ∈ Set.Icc 1 (base a),
        Tendsto (fun n => (X (φ n):ℝ)/size m a (k n)) atTop (𝓝 t) := by
  obtain ⟨i,hi,h⟩ := extraction_forall_of_frequently fun n =>
    (hx.eventually (decompose m ha n)).frequently
  choose k hk t ht he using h
  have htop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨x,hx',j,hj,hl⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨l,hll,hres⟩ := Moving.settle_subseq (k ∘ j)
  refine ⟨i ∘ j ∘ l,hi.comp (hj.comp hll),k ∘ j ∘ l,
    htop.comp (hj.comp hll).tendsto_atTop,stable_of_settles hres,x,hx',?_⟩
  refine (hl.comp hll.tendsto_atTop).congr fun n => ?_
  simp only [Function.comp_apply,he,mul_div_cancel_right₀ _ (size_pos ..).ne']

/-- Each sequence tending to infinity admits a weakly convergent
subsequence. In its own grid units this subsequence converges in total
variation, with exactly the positive dyadics as atoms. -/
theorem atomic_subsequence (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      StablePowers k ∧ ∃ t ∈ Set.Icc 1 (base a), ∃ p,
        AtomicLimit (block m K a) (topRate/a) (X ∘ φ) k ((t * unitScale m) ^ (topRate/a))⁻¹ p ∧
        ∀ d, 0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j := by
  obtain ⟨φ,hφ,k,hk,hres,t,ht,h⟩ := stable_subsequence m ha hx
  have ht' := zero_lt_one.trans_le ht.1
  obtain ⟨p,hp⟩ := gap_law hm K ha hk hres ht' (X := X ∘ φ) h
  exact ⟨φ,hφ,k,hk,hres,t,ht,p,hp,atoms_iff hm ha hk ht' h hp⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
