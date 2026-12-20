module

public import ArithmeticDerivative.Partial.Rational.Index
public import NumberTheory.ValuationEquations.SignLaw
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Two partial derivatives with prescribed ratio

Write p a = A c and q b = B c with coprime integers A, B.
Bézout gives a single nonzero integer t = c/x. The two equations
on t use only the valuations of c, including when a or b vanishes.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.ValuationEquations

variable {p q : ℕ} {a b c x : ℚ} {A B t T U : ℤ}

def fiber (p q : ℕ) (a b : ℚ) := {x : ℚ | dp p x = a ∧ dp q x = b}

def ray (p q : ℕ) (A B : ℤ) (c : ℚ) := fiber p q (A*c/p) (B*c/q)

theorem fiber_finite (hp : p.Prime) (hq : q.Prime) (h : a ≠ 0 ∨ b ≠ 0) :
    (fiber p q a b).Finite :=
  (simultaneous p q a b).finite_toSet.subset fun _ hx => (mem_simultaneous hp hq h).mpr hx

theorem dp_scaled (hp : p.Prime) : dp p x = A*c/p ↔ x*(padicValRat p x : ℚ) = A*c := by
  rw [dp_eq hp,div_left_inj₀ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]

theorem component (hp : p.Prime) (hc : c ≠ 0) (ht : t ≠ 0) :
    dp p (c/t) = A*c/p ↔ A*t + (padicValInt p t : ℤ) = padicValRat p c := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  rw [dp_scaled hp,padicValRat.div hc hn,padicValRat.of_int,div_mul_eq_mul_div,
    div_eq_iff hn,mul_comm (A:ℚ),mul_assoc,mul_right_inj' hc]
  rw [← Int.cast_mul,Int.cast_inj,sub_eq_iff_eq_add,eq_comm]

theorem ray_nonzero (hp : p.Prime) (hq : q.Prime) (h : IsCoprime A B) (hc : c ≠ 0) :
    (A*c/p : ℚ) ≠ 0 ∨ (B*c/q : ℚ) ≠ 0 := by
  by_cases ha : A = 0
  · have hb : B ≠ 0 := by rintro rfl; obtain ⟨u,v,hu⟩ := h; simp [ha] at hu
    exact .inr (div_ne_zero (mul_ne_zero (by exact_mod_cast hb) hc) (by exact_mod_cast hq.ne_zero))
  exact .inl (div_ne_zero (mul_ne_zero (by exact_mod_cast ha) hc) (by exact_mod_cast hp.ne_zero))

theorem nodes_bij (hp : p.Prime) (hq : q.Prime) (h : IsCoprime A B) (hc : c ≠ 0) :
    Set.BijOn (fun t : ℤ => c/t)
      (nodes p q A B (padicValRat p c) (padicValRat q c)) (ray p q A B c) := by
  refine ⟨fun t ht => ⟨(component hp hc ht.1).mpr ht.2.1,
    (component hq hc ht.1).mpr ht.2.2⟩,?_,?_⟩
  · intro t _ u _ he
    simp only [div_eq_mul_inv,mul_right_inj' hc,inv_inj,Int.cast_inj] at he
    exact he
  intro x hx
  have hn : x ≠ 0 := by
    rintro rfl
    obtain ⟨he,hf⟩ := hx
    have hv := ray_nonzero hp hq h hc
    simp [dp] at he hf
    tauto
  obtain ⟨u,v,hu⟩ := h
  let t := u*padicValRat p x + v*padicValRat q x
  have he : x*t = c := by
    have hu' : (u:ℚ)*A + v*B = 1 := by exact_mod_cast hu
    unfold t
    push_cast
    calc
      _ = u*(x*(padicValRat p x : ℚ)) + v*(x*(padicValRat q x : ℚ)) := by ring
      _ = (u*A+v*B)*c := by rw [(dp_scaled hp).mp hx.1,(dp_scaled hq).mp hx.2]; ring
      _ = c := by rw [hu',one_mul]
  have ht : t ≠ 0 := fun hz => hc (by simp [← he,hz])
  have he' : c/t = x := (div_eq_iff (by exact_mod_cast ht : (t:ℚ) ≠ 0)).mpr he.symm
  refine ⟨t,⟨ht,(component hp hc ht).mp ?_,(component hq hc ht).mp ?_⟩,he'⟩
  · rw [he']; exact hx.1
  rw [he']; exact hx.2

theorem ray_card (hp : p.Prime) (hq : q.Prime) (h : IsCoprime A B) (hc : c ≠ 0) :
    (ray p q A B c).ncard = (nodes p q A B (padicValRat p c) (padicValRat q c)).ncard :=
  (nodes_bij hp hq h hc).ncard_eq.symm

/-- Any prescribed pair with nonzero first coordinate lies on a
primitive ray, uniquely oriented here by the positive first weight. -/
theorem direction (hp : p.Prime) (hq : q.Prime) (ha : a ≠ 0) (b : ℚ) :
    ∃ (A B : ℤ) (c : ℚ), 0 < A ∧ IsCoprime A B ∧ c ≠ 0 ∧
      a = A*c/p ∧ b = B*c/q ∧ (0 < B ↔ 0 < a*b) ∧ (B < 0 ↔ a*b < 0) := by
  let r : ℚ := (q*b)/(p*a)
  have h₁ : (0:ℚ) < p := by exact_mod_cast hp.pos
  have h₂ : (0:ℚ) < q := by exact_mod_cast hq.pos
  have h₃ : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
  have hd : (p:ℚ)*a ≠ 0 := mul_ne_zero h₁.ne' ha
  have he : r * (p*a^2) = q*(a*b) := by
    unfold r
    rw [sq,← mul_assoc (p:ℚ),← mul_assoc,div_mul_cancel₀ _ hd]
    ring
  have h₄ : 0 < (p:ℚ)*a^2 := by positivity
  refine ⟨r.den,r.num,p*a/r.den,by exact_mod_cast r.den_pos,?_,div_ne_zero hd h₃.ne',?_,?_,?_,?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm,Int.gcd,Int.natAbs_natCast]
    exact r.reduced
  · push_cast
    rw [mul_div_cancel₀ _ h₃.ne',mul_comm (p:ℚ),mul_div_cancel_right₀ _ h₁.ne']
  · rw [mul_div_assoc',← div_mul_eq_mul_div, r.num_div_den, div_mul_cancel₀ _ hd,
      mul_comm (q:ℚ),mul_div_cancel_right₀ _ h₂.ne']
  · rw [Rat.num_pos,← mul_pos_iff_of_pos_right h₄,he,mul_pos_iff_of_pos_left h₂]
  rw [Rat.num_neg,← mul_lt_mul_iff_left₀ h₄,he,zero_mul,← mul_zero (q:ℚ),mul_lt_mul_iff_right₀ h₂,mul_zero]

theorem other_val (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    padicValRat p (q:ℚ) = 0 := by
  rw [padicValRat.of_nat,← Nat.factorization_def _ hp,hq.factorization,
    Finsupp.single_eq_of_ne hpq,Nat.cast_zero]

theorem assign (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (T U : ℤ) :
    ∃ c : ℚ, c ≠ 0 ∧ padicValRat p c = T ∧ padicValRat q c = U := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have ha : (p:ℚ)^T ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hb : (q:ℚ)^U ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  refine ⟨_,mul_ne_zero ha hb,?_,?_⟩
  · rw [padicValRat.mul ha hb,padicValRat.zpow,padicValRat.zpow,
      other_val hp hq hpq,padicValRat.self hp.one_lt,mul_one,mul_zero,add_zero]
  rw [padicValRat.mul ha hb,padicValRat.zpow,padicValRat.zpow,
    other_val hq hp hpq.symm,padicValRat.self hq.one_lt,mul_one,mul_zero,zero_add]

theorem finite_of_coprime (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : IsCoprime A B) (T U : ℤ) : (nodes p q A B T U).Finite := by
  obtain ⟨c,hc,rfl,rfl⟩ := assign hp hq hpq T U
  exact (nodes_bij hp hq h hc).finite_iff_finite.mpr (fiber_finite hp hq (ray_nonzero hp hq h hc))

/-- Realize a prescribed count by choosing the two valuations of the scale factor. -/
theorem ray_attain (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : IsCoprime A B) (hA : 0 < A) (k : ℕ) (hk : 0 ≤ B ∨ k ≤ 2) :
    ∃ c : ℚ, c ≠ 0 ∧ (ray p q A B c).ncard = k := by
  obtain ⟨T,U,ht⟩ := (sign_law hp hq hpq hA B k).mpr hk
  obtain ⟨d,hd,h₁,h₂⟩ := assign hp hq hpq T U
  refine ⟨d,hd,?_⟩
  rw [ray_card hp hq h hd,h₁,h₂]
  rwa [← (nodes_finite hp hA T U).cast_ncard_eq,ENat.natCast_inj] at ht

/-- Every nonzero pair of opposite signs has at most two rational inputs. -/
theorem opposite_two (hp : p.Prime) (hq : q.Prime) (h : a*b < 0) :
    (fiber p q a b).ncard ≤ 2 := by
  obtain ⟨A,B,c,ha,hcop,hc,rfl,rfl,_,hb⟩ := direction hp hq (left_ne_zero_of_mul h.ne) b
  rw [← ray,ray_card hp hq hcop hc]
  exact nodes_two hp hq ha (hb.mpr h) _ _

end ArithmeticDerivative.PartialQ
