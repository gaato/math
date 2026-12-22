module

public import ArithmeticDerivative.Conjectures.Collisions.Injective.Height
import NumberTheory.Counting.Adjacent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the next rational slope

For H large, H^16 possible slopes compete with at most H^14 forbidden
values. The code for a forbidden value consists of two smooth numbers,
one small cofactor and two integers encoding the common multiplier.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational.Construction

open Finset Real Filter NumberTheory.FixedPrimes NumberTheory.Rankin

variable {k Q H : ℕ} {w : ℕ → ℚ}

private theorem few (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, (smooth k (2*H^32)).card ≤ H := by
  have ht := (tendsto_pow_atTop (α := ℕ) (by decide : 32 ≠ 0)).eventually
    (few_smooth k (by norm_num : (0:ℝ) < 1/32))
  filter_upwards [eventually_gt_atTop 0,ht] with H hH he
  apply (Nat.cast_le (α := ℝ)).mp
  refine he.trans ?_
  rw [Nat.cast_pow,log_pow]
  norm_num
  rw [show (1:ℝ)/32 * (32 * log H) = log H by ring,exp_log (by positivity)]

private def codes (k H : ℕ) :=
  smooth (k+1) (2*H^32) ×ˢ Icc 1 (H^2) ×ˢ smooth (k+1) (2*H^32) ×ˢ
    range (H^5) ×ˢ range (H^5)

private theorem few_codes (k : ℕ) : ∀ᶠ H : ℕ in atTop, (codes k H).card < H^16 := by
  filter_upwards [few (k+1),eventually_gt_atTop 1] with H hs hH
  simp only [codes,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range]
  calc
    _ ≤ H * (H^2 * (H * (H^5 * H^5))) := by gcongr
    _ = H^14 := by ring
    _ < _ := Nat.pow_lt_pow_right hH (by decide)

private theorem allowed (h : Bound) (hk : k.Prime) (hw : Assigned k w)
    (hs : Separated k w) (hQ : 0 < Q) (hq : Clears Q w) :
    ∀ᶠ H : ℕ in atTop, ∀ t : ℕ → ℚ, Function.Injective t →
      (∀ i < H^16, log k ≤ (t i:ℝ) ∧ 15 * (t i:ℝ) ≤ 16 * log k) →
      (∀ i < H^16, ∃ j : ℕ, (Q:ℚ)*↑(H^16:ℕ)*t i = j) →
      ∃ i < H^16, Separated (k+1) (insertSlope w k (t i)) := by
  filter_upwards [heights h (k+1) hQ,multiplier_bounds h hk hQ,few_codes k,
    eventually_gt_atTop 0] with H hB hC hsize hH
  intro t ht ht' hgrid
  by_contra! hbad
  have hcan (i : ℕ) (hi : i < H^16) :
      ∃ a b c : ℕ, Candidate (k+1) (insertSlope w k (t i)) a b c := by
    have he := hbad i hi
    unfold Separated at he
    push Not at he
    obtain ⟨a,b,c,ha,hab,hc,hb,hx⟩ := he
    exact ⟨a,b,c,ha,hab,hc,hb,hx⟩
  choose! a b c hx using hcan
  have hdata (i : ℕ) (hi : i < H^16) :
      ∃ u v z : ℕ, (u,v,b i,z,(c i).factorization k) ∈ codes k H ∧
        a i = u*v ∧ (Q:ℚ)*slope w (c i) = z := by
    have he := hx i hi
    have hw' := hw.insert (ht' i hi)
    obtain ⟨j,hj⟩ := hgrid i hi
    have hq' := hq.insert (k := k) hj
    obtain ⟨hb,_⟩ := hB _ _ _ _ hw' hq' he
    obtain ⟨u,v,hu,hv,ha,hs,hv'⟩ := he.cofactor hw' hH hb
    obtain ⟨z,hz⟩ := hq (c i)
    obtain ⟨hz',hc⟩ := hC _ _ _ _ _ _ hw (ht' i hi).1 hw' hq' he hz
    refine ⟨u,v,z,?_,ha,hz⟩
    have hl : u ≤ a i := ha.symm ▸ Nat.le_mul_of_pos_right _ hv
    have hlt := he.lt
    simp only [codes,mem_product,mem_Icc,mem_range,mem_smooth]
    exact ⟨⟨hu,by omega,hs⟩,⟨hv,hv'⟩,⟨he.pos.trans he.lt,by omega,he.smooth⟩,hz',hc⟩
  choose! u v z hu using hdata
  let f (i : ℕ) := (u i,v i,b i,z i,(c i).factorization k)
  apply hsize.not_ge
  rw [← card_range (H^16)]
  apply card_le_card_of_injOn f
  · exact fun i hi => (hu i (mem_range.mp hi)).1
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  simp only [f,Prod.mk.injEq] at hij
  obtain ⟨huv,hvv,hb,hz,hc⟩ := hij
  have ha : a j = a i := by rw [(hu i hi').2.1,(hu j hj').2.1,huv,hvv]
  have hv : slope w (c j) = slope w (c i) := by
    apply mul_left_cancel₀ (by positivity : (Q:ℚ) ≠ 0)
    rw [(hu j hj').2.2,(hu i hi').2.2,hz]
  have he := hx i hi'
  refine ht (hs.unique hk he.pos he.lt he.coprime he.smooth rfl rfl he.eq ?_)
  have he' := (hx j hj').eq
  rwa [ha,← hb,slope_insert w k (c j),hv,← hc] at he'

theorem Clears.multiple {R : ℕ} (hq : Clears Q w) (h : Q ∣ R) : Clears R w := by
  intro n
  obtain ⟨x,hx⟩ := hq n
  obtain ⟨v,rfl⟩ := h
  exact ⟨v*x,by rw [Nat.cast_mul,Nat.cast_mul,mul_comm (Q:ℚ),mul_assoc,hx]⟩

private theorem clear_rat {u : ℚ} (hu : 0 ≤ u) (hd : u.den ∣ Q) :
    ∃ x : ℕ, (Q:ℚ)*u = x := by
  obtain ⟨v,rfl⟩ := hd
  refine ⟨v*u.num.toNat,?_⟩
  rw [Nat.cast_mul,mul_comm _ (v:ℚ),mul_assoc,Rat.den_mul_eq_num,Nat.cast_mul]
  exact congrArg ((v:ℚ) * ·) (by exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hu)).symm)

/-- Even inside an arbitrarily short interval immediately above log k
we can choose the next slope. -/
theorem extend_prime (h : Bound) (hk : k.Prime) (hw : Assigned k w) (hs : Separated k w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℚ, log k < (t:ℝ) ∧ (t:ℝ) < log k + δ ∧
      Assigned (k+1) (insertSlope w k t) ∧ Separated (k+1) (insertSlope w k t) := by
  have hp : 0 < log k := log_pos (by exact_mod_cast hk.one_lt)
  let e := min δ (log k / 15)
  have he : 0 < e := lt_min hδ (by positivity)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show log k < log k + e by linarith)
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (show 0 < log k + e - u by linarith)
  have hdq : 0 < d := Rat.cast_pos.mp hd
  obtain ⟨R,hR,hr⟩ := hw.clears
  let Q := R * (u.den*d.den)
  have hQ : 0 < Q := mul_pos hR (mul_pos u.den_pos d.den_pos)
  have hq : Clears Q w := hr.multiple (dvd_mul_right ..)
  obtain ⟨x,hx⟩ := clear_rat (Rat.cast_nonneg.mp (hp.trans hu).le)
    (show u.den ∣ Q from dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  obtain ⟨y,hy⟩ := clear_rat hdq.le (show d.den ∣ Q from dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  obtain ⟨H,hH,ha⟩ := ((eventually_gt_atTop 0).and (allowed h hk hw hs hQ hq)).exists
  let M := H^16
  have hm : (0:ℚ) < M := by unfold M; positivity
  let t (i : ℕ) := u + i/M*d
  have hi : Function.Injective t := by
    intro i j hij
    have h₁ := mul_right_cancel₀ hdq.ne' (add_left_cancel hij : (i:ℚ)/M*d = j/M*d)
    exact_mod_cast (div_left_inj₀ hm.ne').mp h₁
  have ht (i : ℕ) (hi : i < M) : log k < (t i:ℝ) ∧ (t i:ℝ) < log k + e := by
    have hl : u ≤ t i := le_add_of_nonneg_right (by positivity)
    have hn : (i:ℚ)/M < 1 := (div_lt_one hm).mpr (by exact_mod_cast hi)
    have hh : t i < u+d := add_lt_add_right (mul_lt_of_lt_one_left hdq hn) _
    have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
    rw [Rat.cast_add u d] at hh'
    exact ⟨hu.trans_le (Rat.cast_le.mpr hl),by linarith⟩
  have hb (i : ℕ) (hi : i < M) : log k ≤ (t i:ℝ) ∧ 15 * (t i:ℝ) ≤ 16 * log k := by
    obtain ⟨hl,hr⟩ := ht i hi
    exact ⟨hl.le,by linarith only [hr,show e ≤ log k / 15 from min_le_right ..]⟩
  have hg (i : ℕ) (_ : i < M) : ∃ j : ℕ, (Q:ℚ)*M*t i = j := by
    refine ⟨M*x+i*y,?_⟩
    rw [Nat.cast_add,Nat.cast_mul M x,Nat.cast_mul i y,← hx,← hy]
    unfold t
    field_simp
  obtain ⟨i,hi',hs'⟩ := ha t hi hb hg
  obtain ⟨hl,hh⟩ := ht i hi'
  exact ⟨t i,hl,hh.trans_le (add_le_add_right (min_le_left ..) _),hw.insert (hb i hi'),hs'⟩

end ArithmeticDerivative.Collision.Rational.Construction
