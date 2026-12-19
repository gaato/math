module

public import ArithmeticDerivative.Affine.Egyptian

/-!
# Completing a cofactor with one prime

The deficit a m − D(m) is determined by m whenever a completion exists.
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory

namespace Affine

/-- The two unit offsets are (x,y) = (0,1) and (1,0). -/
def Branch (x y n : ℕ) : Prop := ∃ a : ℕ, 0 < a ∧ D n + x = a*n + y

variable {n m p q a c e x y : ℕ}

theorem plus : Branch 0 1 n ↔ Giuga n := by simp [Branch,giuga_iff]

theorem minus : Branch 1 0 n ↔ n ∣ D n + 1 := by
  constructor
  · rintro ⟨a,_,h⟩
    rw [h,add_zero]
    exact dvd_mul_left ..
  rintro ⟨a,ha⟩
  have h0 : a ≠ 0 := by rintro rfl; simp at ha
  exact ⟨a,Nat.pos_of_ne_zero h0,by rw [ha,mul_comm,add_zero]⟩

theorem Branch.squarefree (h : Branch x y n) (hu : x+y = 1) : Squarefree n := by
  rcases (show (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (plus.mp h).squarefree
  obtain ⟨a,_,he⟩ := h
  exact squarefree_offset (a := a) (by rwa [add_zero] at he)

theorem completion_iff (hm : 1 < m) (hp : p.Prime) (hu : x+y = 1) :
    D (m*p)+x = a*(m*p)+y ↔
    ∃ c, 0 < c ∧ c < m ∧ D m + c = a*m ∧ c*p + y = m + x := by
  rw [D_mul,D_prime hp,mul_one,← mul_assoc]
  constructor
  · intro he
    have hl : D m < a*m := by
      by_contra! h
      have := Nat.mul_le_mul_right p h
      omega
    let c := a*m-D m
    have hc : D m + c = a*m := Nat.add_sub_of_le hl.le
    have heq : c*p+y = m+x := by rw [← hc,add_mul] at he; omega
    have hv := Nat.mul_le_mul_left c hp.two_le
    exact ⟨c,by omega,by omega,hc,heq⟩
  rintro ⟨c,_,_,hc,h⟩
  rw [← hc,add_mul]
  omega

theorem unique_deficit {b : ℕ} (hc : 0 < c) (hc' : c < m) (he : 0 < e) (he' : e < m)
    (ha : D m + c = a*m) (hb : D m + e = b*m) : a = b ∧ c = e := by
  have h : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have ht := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at ht
      omega
    · exact h
    have ht := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at ht
    omega
  exact ⟨h,by subst b; omega⟩

/-- Fix the cofactor and a sign. At most one prime can complete it,
even allowing the slope a to vary. -/
theorem completion_unique (hm : 1 < m) (hp : p.Prime) (hq : q.Prime) (hu : x+y = 1)
    (h : Branch x y (m*p)) (g : Branch x y (m*q)) : p = q := by
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨b,_,hb⟩ := g
  obtain ⟨c,hc,hc',ha,ht⟩ := (completion_iff hm hp hu).mp ha
  obtain ⟨e,he,he',hb,hu⟩ := (completion_iff hm hq hu).mp hb
  obtain ⟨rfl,rfl⟩ := unique_deficit hc hc' he he' ha hb
  exact Nat.eq_of_mul_eq_mul_left hc (by omega)

theorem both_completions (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    {b : ℕ} (ha : D (m*p) = a*(m*p) + 1) (hb : D (m*q)+1 = b*(m*q)) :
    a = b ∧ D m + 1 = a*m ∧ p+1 = m ∧ q = m+1 := by
  obtain ⟨c,hc,hc',ha',ht⟩ := (completion_iff (a := a) hm hp (by decide : 0+1 = 1)).mp
    (by simpa using ha)
  obtain ⟨e,he,he',hb',hu⟩ := (completion_iff (a := b) hm hq (by decide : 1+0 = 1)).mp
    (by simpa using hb)
  obtain ⟨rfl,rfl⟩ := unique_deficit hc hc' he he' ha' hb'
  have hd : c ∣ 2 := by
    rw [Nat.dvd_add_iff_right (dvd_mul_right c p),show c*p+2 = c*q by omega]
    exact dvd_mul_right ..
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl|rfl
  · simp only [one_mul] at ht hu
    omega
  have h2 := hp.two_le
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd with h|h
    · exact h
    rcases hq.eq_two_or_odd with h'|h' <;> omega
  have hm5 : m = 5 := by omega
  rw [hm5,D_prime (by decide : Nat.Prime 5)] at ha'
  omega

end Affine

end ArithmeticDerivative
