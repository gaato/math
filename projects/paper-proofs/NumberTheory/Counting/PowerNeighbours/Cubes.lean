module

public import NumberTheory.Counting.PowerNeighbours.Gaussian
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large cube divisors of values of the polynomial n²+1
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open Zsqrtd

variable {K q : ℕ}

def largeCubes (K : ℕ) := (Icc 1 (K^2)).filter fun q =>
  q^2 + 1 ≤ K^4 ∧ ∃ t : ℕ, K < t ∧ t^3 ∣ q^2 + 1

private theorem encode (h : q ∈ largeCubes K) :
    ∃ w z : GaussianInt, point q = w*z^3 ∧ (K:ℤ) < z.norm ∧
      0 < w.norm ∧ w.norm ≤ K := by
  obtain ⟨_,hq,t,ht,hd⟩ := mem_filter.mp h
  obtain ⟨w,z,he,hz⟩ := cube_factor hd
  have hz' : (K:ℤ) < z.norm := (Int.ofNat_lt.mpr ht).trans_le hz
  have hn : (q:ℤ)^2 + 1 = w.norm * z.norm^3 := by
    rw [← norm_point,he,norm_mul]
    simp [pow_succ]
  have hw := GaussianInt.norm_nonneg w
  refine ⟨w,z,he,hz',?_,?_⟩
  · by_contra! h'
    rw [le_antisymm h' hw,zero_mul] at hn
    nlinarith
  by_contra! h'
  have hu : (q:ℤ)^2 + 1 ≤ (K:ℤ)^4 := by exact_mod_cast hq
  apply (hn.symm.trans_le hu).not_gt
  rw [pow_succ']
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h'.le
    (pow_lt_pow_left₀ hz' (by positivity) (by decide)) (by positivity) (by omega)

private def box (K : ℕ) : Finset ℤ := Icc (-(K.sqrt:ℤ)) K.sqrt

private theorem box_mem {x : ℤ} (h : x^2 ≤ (K:ℤ)) : x ∈ box K := by
  have he : x.natAbs^2 ≤ K := by
    rw [sq,← Int.ofNat_le,Int.natAbs_mul_self,← sq]
    exact h
  have := Nat.le_sqrt'.mpr he
  rw [box,mem_Icc]
  omega

/-- If n²+1 ≤ K⁴ has a cube divisor with base greater than K, encode n
by a Gaussian integer of norm at most K and one of eight sectors. -/
theorem largeCubes_bound (hK : 0 < K) : (largeCubes K).card ≤ 72*K := by
  choose! w z he hz hw hu using (fun q (hq : q ∈ largeCubes K) => encode hq)
  let key (q : ℕ) := ((w q).re,(w q).im,sector (z q))
  let T := box K ×ˢ box K ×ˢ (univ : Finset (Bool × Bool × Bool))
  have hi : (largeCubes K).card ≤ T.card := by
    apply card_le_card_of_injOn key
    · intro q hq
      have h : (w q).re^2 + (w q).im^2 ≤ (K:ℤ) := by
        have h' := hu q hq
        simp only [norm] at h'
        nlinarith only [h']
      exact mem_product.mpr ⟨box_mem (by nlinarith),mem_product.mpr
        ⟨box_mem (by nlinarith),mem_univ _⟩⟩
    intro a ha b hb h
    simp only [key,Prod.mk.injEq] at h
    have eq : w a = w b := Zsqrtd.ext h.1 h.2.1
    exact sector_unique (mem_Icc.mp (mem_filter.mp ha).1).2
      (mem_Icc.mp (mem_filter.mp hb).1).2 (hw a ha) (hz a ha) (hz b hb)
      h.2.2 (he a ha) (by rw [eq]; exact he b hb)
  refine hi.trans ?_
  have hx : (box K).card = 2*K.sqrt+1 := by
    rw [box,Int.card_Icc]
    omega
  have hp : 1 ≤ K.sqrt := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ K from hK))
  simp [T,hx]
  nlinarith [Nat.sqrt_le K]

end NumberTheory.Counting.PowerNeighbours
