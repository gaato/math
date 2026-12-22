module

public import NumberTheory.RationalHeight.Finite
public import Mathlib.Data.Set.Card

/-!
# Certified finite searches

At a nonzero target the clearing integer z determines the input uniquely.
For fixed parameters the number of candidates grows at most polynomially
in the bit length of the target.
-/

@[expose] public section
namespace NumberTheory.RationalHeight

open Finset

variable {f : ℚ → ℚ} {m C d : ℕ} {a x : ℚ}

/-- Bound the multiplier numerator instead of searching a box of fractions. -/
def radius (m C d : ℕ) (a : ℚ) :=
  C * (Nat.log 2 (2 * (m * height a * C * (2*d)^d)^2) + 1)^d

theorem Estimate.candidate (hf : Estimate f m C d) (ha : a ≠ 0) (he : f x = a) :
    ∃ z : ℤ, z ≠ 0 ∧ z.natAbs ≤ radius m C d a ∧ x = a*m/z := by
  have hx : x ≠ 0 := by rintro rfl; exact ha (he.symm.trans hf.zero)
  obtain ⟨z,hz,h⟩ := hf.bound x
  have hn : z ≠ 0 := fun h => ha (by rw [← he,hz,h]; simp)
  have hu := hf.power_bound ha hx (j := 0) (by simpa using he)
  norm_num at hu
  have hm := hf.pos
  refine ⟨z,hn,h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.log_mono_right (height_cutoff hu)) 1) d)),?_⟩
  rw [eq_div_iff (by exact_mod_cast hn : (z : ℚ) ≠ 0)]
  exact (div_eq_iff (by positivity : (m : ℚ) ≠ 0)).mp (hz.symm.trans he)

/-- Candidate indices for a nonzero level. -/
def indices (R : ℕ) : Finset ℤ := (Icc (-(R:ℤ)) (R:ℤ)).erase 0

theorem indices_card (R : ℕ) : (indices R).card = 2*R := by
  rw [indices,card_erase_of_mem (by simp),Int.card_Icc]
  omega

/-- Empty output at zero carries no completeness claim. -/
def search (f : ℚ → ℚ) (m C d : ℕ) (a : ℚ) : Finset ℚ :=
  if a = 0 then ∅ else
    ((indices (radius m C d a)).image fun z : ℤ => a*m/z).filter fun x => f x = a

theorem Estimate.mem_search (hf : Estimate f m C d) (ha : a ≠ 0) :
    x ∈ search f m C d a ↔ f x = a := by
  rw [search,ite_eq_right ha,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨z,hz,hb,he⟩ := hf.candidate ha h
  exact mem_image.mpr ⟨z,mem_erase.mpr ⟨hz,mem_Icc.mpr (by omega)⟩,he.symm⟩

theorem search_card (f : ℚ → ℚ) (m C d : ℕ) (a : ℚ) :
    (search f m C d a).card ≤ 2 * radius m C d a := by
  rw [search]
  split
  · simp
  exact (card_filter_le ..).trans (card_image_le.trans (indices_card _).le)

theorem Estimate.card_le (hf : Estimate f m C d) (ha : a ≠ 0) :
    Set.ncard {x : ℚ | f x = a} ≤ 2 * radius m C d a := by
  have he : {x : ℚ | f x = a} = ↑(search f m C d a) := by
    ext
    exact (hf.mem_search ha).symm
  rw [he,Set.ncard_coe_finset]
  exact search_card ..

end NumberTheory.RationalHeight
