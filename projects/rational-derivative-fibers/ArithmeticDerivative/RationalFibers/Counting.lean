module

public import ArithmeticDerivative.Affine.Homogeneous
public import NumberTheory.Counting.Smooth
public import ArithmeticDerivative.RationalFibers.Height

/-!
# Uniform bounds for rational fibers outside prime multiples
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open NumberTheory.RationalHeight
open NumberTheory

noncomputable section
open Finset Real Filter Topology Rankin
open scoped Classical

variable {t : ℚ} {N d : ℕ} {B : ℝ} {S : Finset ℚ}

theorem denominator_card (hS : ∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Dq x = t) :
    (S.image Rat.den).card ≤ Counting.count (fun n => n ∣ D n) N := by
  have get (d) (hd : d ∈ S.image Rat.den) :
      ∃ n : ℕ, 0 < d ∧ d ≤ N ∧ n.Coprime d ∧ Dq ((n:ℚ)/d) = t := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hl,hu,ht⟩ := hS x hx
    exact ⟨x.num.natAbs,x.den_pos,(height_iff.mp hu).2,x.reduced,by rwa [UnitPreimages.repr hl]⟩
  refine card_le_card_of_injOn core ?_ ?_
  · intro d hd
    obtain ⟨_,hl,hu,_⟩ := get d hd
    simp only [mem_coe,mem_filter,mem_Ioc]
    exact ⟨⟨Nat.pos_of_dvd_of_pos (core_dvd hl) hl,(Nat.le_of_dvd hl (core_dvd hl)).trans hu⟩,
      core_integral d⟩
  intro d hd e he h
  obtain ⟨n,hd,_,hn,hd'⟩ := get d hd
  obtain ⟨m,he,_,hm,he'⟩ := get e he
  exact core_injective hd he hn hm (hd'.trans he'.symm) h

theorem numerator_unique (t : ℚ) (hd : 0 < d) (K : ℝ) :
    UniqueAbove (fun n => n.Coprime d ∧ Extra t ((n:ℚ)/d)) K := by
  intro m p q hm hp hq _ _ h g
  let c := (m:ℚ)/d
  have hc : 0 < c := by unfold c; positivity
  have h₁ : (↑(m*p):ℚ)/d = c*p := by unfold c; push_cast; ring
  have h₂ : (↑(m*q):ℚ)/d = c*q := by unfold c; push_cast; ring
  obtain ⟨hcop,h⟩ := h
  obtain ⟨_,g⟩ := g
  rw [h₁] at h
  rw [h₂] at g
  have he : Dq c*p + c = t := (mul_prime c hp).symm.trans h.1
  have hv : Dq c*q + c = t := (mul_prime c hq).symm.trans g.1
  have hne : Dq c ≠ 0 := by
    intro hdc
    rw [hdc,zero_mul,zero_add] at he
    apply h.2
    refine ⟨⟨he ▸ hc.ne',p,hp,by rw [he]⟩,?_⟩
    rw [← he,← h₁,reduced_den hd hcop]
    exact (reduced_den hd (hcop.of_dvd_left (dvd_mul_right ..))).symm
  exact_mod_cast mul_left_cancel₀ hne (add_right_cancel (he.trans hv.symm))

theorem numerator_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ d : ℕ, 0 < d → ∀ S : Finset ℚ,
      (∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x ∧ x.den = d) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) := by
  filter_upwards [uniform hb] with N h t d hd S hS
  let f := fun x : ℚ => x.num.natAbs
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    obtain ⟨hl,_,_,h₁⟩ := hS x hx
    obtain ⟨hr,_,_,h₂⟩ := hS y hy
    dsimp [f] at he
    rw [← UnitPreimages.repr hl,← UnitPreimages.repr hr,he,h₁,h₂]
  rw [← card_image_of_injOn hi]
  apply h _ _ (numerator_unique t hd _)
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hl,hu,hv,rfl⟩ := hS x hx
  exact ⟨Int.natAbs_pos.mpr (Rat.num_pos.mpr hl).ne',(height_iff.mp hu).1,x.reduced,
    by simpa only [f,UnitPreimages.repr hl] using hv⟩

theorem positive_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, 0 < x ∧ height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) := by
  filter_upwards [numerator_card (by linarith : 0 < B+1), eventually_gt_atTop 0,
      rootLog_top.eventually (Affine.homogeneous_small zero_lt_one zero_lt_one)]
    with N hn hN hd t S hS
  have hc := (Nat.cast_le (α := ℝ)).mpr (denominator_card (N := N) (t := t)
    (S := S) (fun x hx => ⟨(hS x hx).1,(hS x hx).2.1,(hS x hx).2.2.1⟩))
  have hu := hc.trans (hd N hN (by rw [one_mul,rootLog_sq]))
  have he := card_eq_sum_card_fiberwise (s := S) (t := S.image Rat.den) (f := Rat.den)
    (fun _ h => mem_image_of_mem _ h)
  rw [he,Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => N * exp (-((B+1)*rootLog N))) ?_).trans ?_
  · intro d hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    apply hn t _ x.den_pos
    intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    exact ⟨(hS y hy).1,(hS y hy).2.1,(hS y hy).2.2,hd⟩
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans (le_of_eq ?_)
  rw [mul_left_comm,← exp_add]
  ring_nf

theorem signed_card (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, ∀ S : Finset ℚ,
      (∀ x ∈ S, height x ≤ N ∧ Extra t x) →
      (S.card:ℝ) ≤ N * exp (-(B*rootLog N)) := by
  filter_upwards [positive_card (by linarith : 0 < B+1),
      rootLog_top.eventually (eventually_ge_atTop (B+2)),eventually_gt_atTop 0]
    with N h hn hN t S hS
  let P := S.filter (0 < ·)
  let M := S.filter (· < 0)
  have hpos := h t P (fun x hx => ⟨(mem_filter.mp hx).2,hS x (mem_filter.mp hx).1⟩)
  have hneg := h (-t) (M.image Neg.neg) (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    exact ⟨neg_pos.mpr hl,by rw [height_neg]; exact (hS y hy).1,(hS y hy).2.neg⟩)
  rw [card_image_of_injective _ neg_injective] at hneg
  have hc : S ⊆ insert 0 (P ∪ M) := by
    intro x hx
    rcases lt_trichotomy 0 x with hl|hl|hl
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩))
    · exact mem_insert.mpr (.inl hl.symm)
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,hl⟩))
  have hsum : (S.card:ℝ) ≤ P.card + (M.card:ℝ) + 1 := by
    exact_mod_cast (card_le_card hc).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1))
  let X := N * exp (-((B+1)*rootLog N))
  have hx : 1 ≤ X := by
    have he : (B+1)*rootLog N ≤ log N := by
      rw [← rootLog_sq,sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    unfold X
    rw [exp_neg,← div_eq_mul_inv,one_le_div (by positivity),← le_log_iff_exp_le (by positivity)]
    exact he
  have hb' : (3:ℝ) ≤ exp (rootLog N) := by linarith [add_one_le_exp (rootLog N)]
  have he : N * exp (-(B*rootLog N)) = X * exp (rootLog N) := by
    unfold X; rw [mul_assoc,← exp_add]; ring_nf
  rw [he]
  change (P.card:ℝ) ≤ X at hpos
  change (M.card:ℝ) ≤ X at hneg
  exact (show (S.card:ℝ) ≤ X*3 by linarith).trans (mul_le_mul_of_nonneg_left hb' (by linarith))

end

end ArithmeticDerivative.RationalFibers
