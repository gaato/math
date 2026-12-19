module

public import NumberTheory.Correlations.Pairs

/-!
# A convergent series for the shift coefficient and its layers
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

def entry (h : ℕ) (z : Index × Index) : ℝ :=
  if 0 < z.1.2 ∧ 0 < z.2.2 then pairMass z * chance h z else 0

theorem entry_nonneg (h : ℕ) (z : Index × Index) : 0 ≤ entry h z := by
  unfold entry
  split
  · exact mul_nonneg (pairMass_pos z).le (overlap_nonneg _ _ _)
  exact le_rfl

theorem pair_series (h : ℕ) : HasSum (entry h) (coefficient h) := by
  apply hasSum_of_isLUB_of_nonneg _ (entry_nonneg h)
  constructor
  · rintro _ ⟨s,rfl⟩
    let f (z : Index × Index) := max (modulus z.1) (modulus z.2)
    refine le_trans ?_ (pairSum_le h (s.sup f))
    simp only [entry,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ =>
      mul_nonneg (pairMass_pos _).le (overlap_nonneg _ _ _))
    intro z hz
    obtain ⟨hs,he₁,he₂⟩ := mem_filter.mp hz
    have ht := le_sup (f := f) hs
    exact mem_product.mpr ⟨mem_powers.mpr ⟨he₁,(max_le_iff.mp ht).1⟩,
      mem_powers.mpr ⟨he₂,(max_le_iff.mp ht).2⟩⟩
  · intro b hb
    refine ciSup_le fun M => ?_
    suffices pairSum h M = ∑ z ∈ box M, entry h z from
      this ▸ hb (Set.mem_range_self (box M))
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    rw [entry,ite_eq_left ⟨(mem_powers.mp h₁).1,(mem_powers.mp h₂).1⟩]

/-- Adding one power of one prime changes a single layer of the series. -/
def layer (i j : ℕ) (z : Index × Index) : ℝ :=
  if z.1.1 = i ∧ z.2.1 = i ∧ min z.1.2 z.2.2 = j then
    (1/(p i:ℝ))^(max z.1.2 z.2.2 + 2) else 0

private def ray (i j k : ℕ) (z : Index × Index) : ℝ :=
  if z.1 = (i,j) ∧ z.2.1 = i ∧ k ≤ z.2.2 then (1/(p i:ℝ))^(z.2.2+2) else 0

private theorem ray_series (i j k : ℕ) :
    HasSum (ray i j k) ((1/(p i:ℝ))^(k+2) * (1-1/(p i:ℝ))⁻¹) := by
  let g : ℕ → Index × Index := fun n => ((i,j),(i,k+n))
  have hg : Function.Injective g := by intro x y; simp [g]
  have hv (z) (hz : z ∉ Set.range g) : ray i j k z = 0 := by
    refine ite_eq_right fun ⟨ha,hb,hc⟩ => hz ⟨z.2.2-k,?_⟩
    exact Prod.ext ha.symm (Prod.ext hb.symm (Nat.add_sub_of_le hc))
  rw [← hg.hasSum_iff hv]
  have ht : (1:ℝ) < p i := by exact_mod_cast (PrimeSeries.prime i).one_lt
  refine ((hasSum_geometric_of_lt_one (by positivity)
    (by rw [div_lt_one (by positivity)]; exact ht)).mul_left ((1/(p i:ℝ))^(k+2))).congr_fun fun n => ?_
  simp only [Function.comp_apply,g,ray,Nat.le_add_right,and_self,↓reduceIte,← pow_add,add_right_comm k n 2]

def gain (q j : ℕ) : ℝ := ((q:ℝ)+1) / ((q-1:ℝ) * (q:ℝ)^(j+2))

theorem gain_pos {q : ℕ} (hq : q.Prime) (j : ℕ) : 0 < gain q j := by
  have h : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  unfold gain
  exact div_pos (by positivity) (mul_pos (sub_pos.mpr h) (by positivity))

theorem layer_series (i j : ℕ) : HasSum (layer i j) (gain (p i) j) := by
  have ha := (ray_series i j j).add
    ((Equiv.prodComm _ _).hasSum_iff.mpr (ray_series i j (j+1)))
  have hp : (1:ℝ) < p i := by exact_mod_cast (PrimeSeries.prime i).one_lt
  have hv : (1/(p i:ℝ))^(j+2) * (1-1/(p i:ℝ))⁻¹ +
      (1/(p i:ℝ))^(j+1+2) * (1-1/(p i:ℝ))⁻¹ = gain (p i) j := by
    rw [show j+1+2 = j+2+1 by omega,pow_succ _ (j+2),gain]
    have := sub_pos.mpr hp
    rw [show 1-1/(p i:ℝ) = ((p i:ℝ)-1)/p i by field_simp]
    simp only [div_pow,one_pow]
    field_simp
  rw [hv] at ha
  refine ha.congr_fun ?_
  rintro ⟨⟨u,a⟩,⟨v,b⟩⟩
  simp only [layer,ray,Function.comp_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Prod.mk.injEq]
  split_ifs <;> first | omega | simp
  all_goals congr 1; omega

end NumberTheory.Correlations
