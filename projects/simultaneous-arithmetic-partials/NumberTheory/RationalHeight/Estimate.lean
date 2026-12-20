module

public import NumberTheory.RationalHeight.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on maps of the rationals of the form x ↦ x z(x) / m

A fixed denominator clears every multiplier f(x)/x. Its numerator grows
at most polynomially in the number of bits of the rational input. Addition
takes the larger degree and composition adds the degrees.
-/

@[expose] public section
namespace NumberTheory.RationalHeight

/-- Denominator m and bound C times the dth power of the binary length
for the multiplier numerator. No reduced-form assumption is made. -/
structure Estimate (f : ℚ → ℚ) (m C d : ℕ) : Prop where
  pos : 0 < m
  bound : ∀ x : ℚ, ∃ z : ℤ, f x = x*z/m ∧ z.natAbs ≤ C*bits x^d

variable {f g : ℚ → ℚ} {m n C B d e : ℕ}

theorem scalar_estimate (c : ℚ) :
    Estimate (fun x => c*x) c.den c.num.natAbs 0 := by
  refine ⟨c.den_pos,fun x => ⟨c.num,?_,by simp⟩⟩
  rw [mul_div_assoc,c.num_div_den,mul_comm]

namespace Estimate

theorem add (hf : Estimate f m C d) (hg : Estimate g n B e) :
    Estimate (fun x => f x + g x) (m*n) (C*n+B*m) (max d e) := by
  have hm := hf.pos
  have hn := hg.pos
  refine ⟨mul_pos hm hn,fun x => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hf.bound x
  obtain ⟨v,hv,hv'⟩ := hg.bound x
  refine ⟨u*n+v*m,?_,?_⟩
  · rw [hu,hv]
    push_cast
    field_simp
  apply le_trans (Int.natAbs_add_le ..)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_mul,
    mul_right_comm C,mul_right_comm B]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (hu'.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos _) (le_max_left ..)))))
    (Nat.mul_le_mul_right _ (hv'.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos _) (le_max_right ..)))))

theorem neg (hf : Estimate f m C d) : Estimate (fun x => -f x) m C d := by
  refine ⟨hf.pos,fun x => ?_⟩
  obtain ⟨z,hz,h⟩ := hf.bound x
  exact ⟨-z,by simp [hz,mul_neg,neg_div],by simpa⟩

theorem sub (hf : Estimate f m C d) (hg : Estimate g n B e) :
    Estimate (fun x => f x - g x) (m*n) (C*n+B*m) (max d e) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem height_bound (hf : Estimate f m C d) (x : ℚ) :
    height (f x) ≤ m*(C+1)*height x^(d+1) := by
  obtain ⟨z,hz,h⟩ := hf.bound x
  have hv : height (z : ℚ) ≤ (C+1)*height x^d := by
    rw [height,Rat.num_intCast,Rat.den_intCast]
    exact max_le (h.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (bits_le x) _)))
      (Nat.mul_pos (Nat.succ_pos _) (pow_pos (height_pos x) _))
  rw [hz]
  apply le_trans (height_div_le ..)
  rw [height_nat hf.pos]
  calc
    _ ≤ height x*((C+1)*height x^d)*m :=
      Nat.mul_le_mul_right _ ((height_mul_le ..).trans (Nat.mul_le_mul_left _ hv))
    _ = _ := by ring

theorem bits_bound (hf : Estimate f m C d) (x : ℚ) :
    bits (f x) ≤ (m*(C+1)+(d+1))*bits x := by
  rw [add_mul]
  exact (bits_of_height (hf.height_bound x)).trans
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (bits_pos x)) _)

/-- Under composition the degrees add. -/
theorem comp (hg : Estimate g n B e) (hf : Estimate f m C d) :
    Estimate (fun x => g (f x)) (m*n) (C*B*(m*(C+1)+(d+1))^e) (d+e) := by
  refine ⟨mul_pos hf.pos hg.pos,fun x => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hf.bound x
  obtain ⟨v,hv,hv'⟩ := hg.bound (f x)
  refine ⟨u*v,?_,?_⟩
  · rw [hv,hu,Int.cast_mul,Nat.cast_mul]
    ring
  rw [Int.natAbs_mul]
  calc
    _ ≤ C*bits x^d*(B*((m*(C+1)+(d+1))*bits x)^e) :=
      Nat.mul_le_mul hu' (hv'.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (hf.bits_bound _) _)))
    _ = _ := by rw [mul_pow,pow_add]; ring

end Estimate

end NumberTheory.RationalHeight
