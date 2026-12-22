module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two complementary divisors for numbers with small radical
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {x K : ℕ}

def SmallSquare (x K : ℕ) : Prop :=
  ∃ r b : ℕ, 0 < r ∧ r ≤ K ∧ Squarefree r ∧ x = r*b^2

def SmallCube (x K : ℕ) : Prop :=
  ∃ k t : ℕ, 0 < k ∧ radical k ≤ K ∧ x = k*t^3

def UsefulDivisor (x K : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ∣ x ∧ radical m ≤ K ∧ x * (radical m : ℕ)^2 ≤ (K*m)^2

private theorem square {a b : ℕ} (hx : 0 < x) (he : x = a*b^2) (hr : radical a ≤ K) :
    SmallSquare x K := by
  have ha := Nat.pos_of_dvd_of_pos (show a ∣ x from ⟨_,he⟩) hx
  obtain ⟨r,c,h,_,hf,hs⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hd : r ∣ a := ⟨_,hf.symm.trans (mul_comm ..)⟩
  have hm := Nat.le_of_dvd (Nat.radical_pos a) ((dvd_radical_iff hs.isRadical ha.ne').mpr hd)
  exact ⟨r,c*b,h,hm.trans hr,hs,by rw [he,← hf]; ring⟩

private theorem useful {a l : ℕ} (hx : 0 < x) (ha : a ≤ K) (hd : a*l ∣ x)
    (hr : radical (a*l) ≤ a) (hle : x ≤ (K*l)^2) : UsefulDivisor x K := by
  refine ⟨a*l,Nat.pos_of_dvd_of_pos hd hx,hd,hr.trans ha,?_⟩
  exact (Nat.mul_le_mul hle (Nat.pow_le_pow_left hr 2)).trans_eq (by ring)

/-- If two groups of prime factors have small radicals, use the group
with larger repeated part. The ungrouped factor u occurs only once. -/
private theorem pair {u a b l r : ℕ} (hx : 0 < x) (he : x = u * (a*l) * (b*r))
    (hk : u*a*b ≤ K^2) (ha : a ≤ K) (hb : b ≤ K)
    (hl : radical (a*l) ≤ a) (hr : radical (b*r) ≤ b) : UsefulDivisor x K := by
  have hu : x ≤ (K*l)*(K*r) := by
    calc
      _ = u*a*b*(l*r) := by rw [he]; ring
      _ ≤ K^2*(l*r) := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  rcases le_total (K*r) (K*l) with h|h
  · exact useful hx ha (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
      hl (hu.trans (by rw [sq]; exact Nat.mul_le_mul_left _ h))
  exact useful hx hb (by rw [he]; exact dvd_mul_left ..)
    hr (hu.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h))

private theorem radical_le (a b : ℕ) :
    radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

private theorem rad_square {a : ℕ} (ha : 0 < a) : radical (a*a) ≤ a := by
  rw [radical_mul_of_dvd (dvd_refl a)]
  exact Nat.radical_le_self_iff.mpr ha.ne'

/-- For x ≤ K⁵ and rad(x) ≤ K², at least one of three estimates applies.
A cube coefficient need only have radical ≤ K, even when it exceeds K. -/
theorem split (hx : 0 < x) (hk : radical x ≤ K^2) (hupp : x ≤ K^5) :
    SmallSquare x K ∨ SmallCube x K ∨ UsefulDivisor x K := by
  obtain ⟨e,he⟩ := (radical_dvd_self (a := x))
  have hed : e ∣ x := ⟨_,he.trans (mul_comm ..)⟩
  have ep := Nat.pos_of_dvd_of_pos hed hx
  let h := radical e
  have hp : 0 < h := Nat.radical_pos e
  obtain ⟨u,hu⟩ := radical_dvd_radical hed hx.ne'
  obtain ⟨B,hB⟩ := (radical_dvd_self (a := e))
  change radical x = h*u at hu
  change e = h*B at hB
  have bp : 0 < B := Nat.pos_of_dvd_of_pos ⟨_,hB.trans (mul_comm ..)⟩ ep
  have up : 0 < u := Nat.pos_of_dvd_of_pos ⟨_,hu.trans (mul_comm ..)⟩ (Nat.radical_pos x)
  have eq : x = u * B * h^2 := by rw [he,hu,hB]; ring
  let t := radical B
  have tp : 0 < t := Nat.radical_pos B
  obtain ⟨H,hH⟩ := radical_dvd_radical (show B ∣ e from ⟨_,hB.trans (mul_comm ..)⟩) ep.ne'
  change h = t*H at hH
  have pH : 0 < H := Nat.pos_of_dvd_of_pos ⟨_,hH.trans (mul_comm ..)⟩ hp
  have lim : u*H*t ≤ K^2 := (show u*H*t = radical x by rw [hu,hH]; ring).trans_le hk
  by_cases hs : u*t ≤ K
  · exact Or.inl (square hx eq ((radical_le u B).trans
      ((Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr up.ne')).trans hs)))
  have hsmall : H ≤ K := by
    by_contra! hn
    apply lim.not_gt
    rw [sq,mul_right_comm u]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hn
  by_cases ht : t ≤ K
  · have hb : radical (t*(t*B)) ≤ t := by
      rw [radical_mul_of_dvd (dvd_mul_right ..),
        radical_mul_of_dvd (show t ∣ B from radical_dvd_self)]
    exact Or.inr (Or.inr (pair hx (by rw [eq,hH]; ring) lim hsmall ht (rad_square pH) hb))
  -- Separate the primes of exact exponent three from those of higher exponent.
  obtain ⟨C,hC⟩ := (radical_dvd_self (a := B))
  change B = t*C at hC
  have cp : 0 < C := Nat.pos_of_dvd_of_pos ⟨_,hC.trans (mul_comm ..)⟩ bp
  let w := radical C
  have wp : 0 < w := Nat.radical_pos C
  obtain ⟨g,hg⟩ := radical_dvd_radical (show C ∣ B from ⟨_,hC.trans (mul_comm ..)⟩) bp.ne'
  change t = w*g at hg
  have gp : 0 < g := Nat.pos_of_dvd_of_pos ⟨_,hg.trans (mul_comm ..)⟩ tp
  have hl : u*(H*w)*g ≤ K^2 := (show u*(H*w)*g = u*H*t by rw [hg]; ring).trans_le lim
  by_cases hv : H*w ≤ K
  · by_cases hj : g ≤ K
    · have hw : radical (w*(w^2*C)) ≤ w := by
        rw [sq, mul_assoc w w C,radical_mul_of_dvd (dvd_mul_right ..),
          radical_mul_of_dvd (dvd_mul_right ..),
          radical_mul_of_dvd (show w ∣ C from radical_dvd_self)]
      have ha : radical (H*w*(H*(w^2*C))) ≤ H*w := by
        rw [mul_mul_mul_comm]
        exact (radical_le (H*H) (w*(w^2*C))).trans
          (Nat.mul_le_mul (rad_square pH) hw)
      have hb : radical (g*g^2) ≤ g := by
        rw [← pow_succ',radical_pow _ (by decide : 2+1 ≠ 0)]
        exact Nat.radical_le_self_iff.mpr gp.ne'
      exact Or.inr (Or.inr (pair hx (by rw [eq,hH,hC,hg]; ring) hl hv hj ha hb))
    have hle : u*H*w ≤ K := by
      by_contra! hn
      apply hl.not_gt
      rw [sq,← mul_assoc u]
      exact Nat.mul_lt_mul_of_lt_of_lt hn (by omega)
    have ha : radical (u*(H*H)*C) ≤ K := by
      apply (radical_le (u*(H*H)) C).trans
      exact (Nat.mul_le_mul_right _ ((radical_le u (H*H)).trans
        (Nat.mul_le_mul (Nat.radical_le_self_iff.mpr up.ne') (rad_square pH)))).trans hle
    exact Or.inr (Or.inl ⟨u*(H*H)*C,t,by positivity,ha,by rw [eq,hH,hC]; ring⟩)
  -- The square divisor (Htw)² now exceeds K⁴.
  obtain ⟨v,hv'⟩ := (radical_dvd_self (a := C))
  change C = w*v at hv'
  have hvp : 0 < v := Nat.pos_of_dvd_of_pos ⟨_,hv'.trans (mul_comm ..)⟩ cp
  have hq : x = u*g*v * ((H*w)*t)^2 := by rw [eq,hH,hC,hv',hg]; ring
  have hle : u*g*v ≤ K := by
    by_contra! hn
    apply hupp.not_gt
    rw [hq,show K^5 = K * (K*K)^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt hn
      (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) (by decide))
  exact Or.inl (square hx hq ((Nat.radical_le_self_iff.mpr (by positivity)).trans hle))

end NumberTheory.Counting.RadicalValues
