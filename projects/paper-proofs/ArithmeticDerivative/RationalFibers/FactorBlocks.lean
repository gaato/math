module

public import ArithmeticDerivative.RationalFibers.Height
import ArithmeticDerivative.Dynamics.Cycles
import ArithmeticDerivative.Growth
import NumberTheory.Counting.BalancedDivisor
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The nonlinear count for a fixed denominator

Write n = hs where s consists of the primes occurring just once. Clear
the denominator of the derivative by multiplying by d². In a fixed fiber
the resulting integer T is constant. A balanced divisor of s determines
its complement by a congruence. In the other case remove two primes p,q
and use a factorization into two nonzero signed divisors. Vanishing of
either factor would put the input back in the prime main term.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers.PowerBound

open Finset NumberTheory.RationalHeight
open scoped Classical

variable {d m n b h s p q u v w N B : ℕ} {T : ℤ} {t : ℚ}

/-- The numerator before reduction of D(n/d) with denominator d². -/
def delta (d n : ℕ) : ℤ := (D n:ℤ)*d - (n:ℤ)*D d

/-- Removing any single prime from the numerator of an extra input
leaves a quotient with nonzero derivative. This version uses only integers. -/
structure Good (d : ℕ) (T : ℤ) (n : ℕ) : Prop where
  reduced : n.Coprime d
  value : delta d n = T
  cofactor_ne : ∀ m p : ℕ, p.Prime → n = m*p → delta d m ≠ 0

private theorem clear_value (hd : 0 < d) (n : ℕ) :
    Dq ((n:ℚ)/d) = (delta d n:ℚ) / (d:ℚ)^2 := by
  rw [Dq_div _ _ (by positivity),Dq_natCast,Dq_natCast,delta]
  push_cast
  rfl

theorem good_of_extra (hd : 0 < d) (hn : 0 < n) (hc : n.Coprime d)
    (he : Extra t ((n:ℚ)/d)) : Good d (t*(d:ℚ)^2).num n := by
  refine ⟨hc,?_,?_⟩
  · rw [← he.1,clear_value hd,div_mul_cancel₀ _ (by positivity),Rat.num_intCast]
  intro m p hp eq h0
  subst n
  have hm : 0 < m := Nat.pos_of_mul_pos_right hn
  have hm' : Dq ((m:ℚ)/d) = 0 := by rw [clear_value hd,h0]; simp
  have hu : (↑(m*p):ℚ)/d = (m:ℚ)/d*p := by push_cast; ring
  have ht := he.1
  rw [hu,mul_prime _ hp,hm',zero_mul,zero_add] at ht
  apply he.2
  rw [← ht,reduced_den hd hc,reduced_den hd (hc.of_dvd_left (dvd_mul_right m p))]
  exact ⟨⟨by positivity,p,hp,hu⟩,rfl⟩

private theorem delta_mul (d m v : ℕ) :
    delta d (m*v) = delta d m*v + (m:ℤ)*d*D v := by
  simp only [delta,D_mul,Nat.cast_add,Nat.cast_mul]
  ring

private theorem delta_prime (d m : ℕ) (hp : p.Prime) :
    delta d (m*p) = delta d m*p + (m:ℤ)*d := by rw [delta_mul,D_prime hp]; simp

private theorem prime_unique (hg : Good d T (m*p)) (hg' : Good d T (m*q))
    (hp : p.Prime) (hq : q.Prime) : p = q := by
  have he := hg.value.trans hg'.value.symm
  rw [delta_prime _ _ hp,delta_prime _ _ hq,add_left_inj] at he
  exact_mod_cast mul_left_cancel₀ (hg.cofactor_ne m p hp rfl) he

/-- Each prime of b occurs once in h*b and is absent from d. -/
private theorem coprime_delta (hs : Squarefree b) (hc : b.Coprime h) (hd : b.Coprime d) :
    IsCoprime (b:ℤ) (delta d (h*b)) := by
  have he := (hc.isCoprime.mul_right hd.isCoprime).mul_right
    ((coprime_D_iff_squarefree b).mpr hs).isCoprime
  rw [delta_mul,add_comm]
  exact he.add_mul_right_right _

private theorem balanced_unique (hs : Squarefree b) (hc : b.Coprime h)
    (hv : 0 < v) (hvb : v ≤ b) (hw : 0 < w) (hwb : w ≤ b)
    (hg : Good d T (h*b*v)) (hg' : Good d T (h*b*w)) : v = w := by
  have hbd := hg.reduced.of_dvd_left
    (show b ∣ h*b*v from (dvd_mul_left ..).trans (dvd_mul_right ..))
  have he := hg.value.trans hg'.value.symm
  rw [delta_mul,delta_mul d (h*b) w] at he
  have hdiv : (b:ℤ) ∣ delta d (h*b) * ((v:ℤ)-w) := by
    refine ⟨(h:ℤ)*d*((D w:ℤ)-D v),?_⟩
    push_cast at he
    linear_combination he
  have hvw := (coprime_delta hs hc hbd).dvd_of_dvd_mul_left hdiv
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hvw (by omega)
  omega

private theorem delta_bound (hd : d ≤ N) (hm : m ≤ N) : (delta d m).natAbs ≤ N^3 := by
  have h₁ := Nat.mul_le_mul ((D_le_sq m).trans (Nat.pow_le_pow_left hm 2)) hd
  have h₂ := Nat.mul_le_mul ((D_le_sq d).trans (Nat.pow_le_pow_left hd 2)) hm
  rw [show N^3 = N^2*N by ring]
  rw [mul_comm (D d)] at h₂
  rw [delta,← Nat.cast_mul,← Nat.cast_mul]
  omega

private def modulus (d m : ℕ) (T : ℤ) := delta d m*T + ((m:ℤ)*d)^2

private theorem pair_identity (hp : p.Prime) (hq : q.Prime)
    (hg : Good d T (m*p*q)) :
    delta d (m*p)*delta d (m*q) = modulus d m T := by
  rw [modulus,← hg.value,delta_prime d (m*p) hq,delta_prime _ _ hp,delta_prime _ _ hq]
  push_cast
  ring

private def signedDivisors (r : ℤ) : Finset ℤ :=
  (r.natAbs.divisors.image (Nat.cast : ℕ → ℤ)) ∪ (r.natAbs.divisors.image fun a : ℕ => -(a:ℤ))

private theorem mem_signed {a r : ℤ} (hr : r ≠ 0) (hd : a ∣ r) : a ∈ signedDivisors r := by
  have ha := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,Int.natAbs_ne_zero.mpr hr⟩
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = _) with he|he
  · exact mem_union_left _ (mem_image.mpr ⟨_,ha,he.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,ha,he.symm⟩)

/-- A fixed cofactor leaves at most twice the divisor bound, uniformly
in T. Bound the modulus using a witness rather than the height of T. -/
private theorem pair_card (hd : d ≤ N) (ha : delta d m ≠ 0)
    (htau : ∀ a : ℕ, 0 < a → a ≤ N^6 → a.divisors.card ≤ B)
    (S : Finset ℕ) (hS : ∀ s ∈ S, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = u*p*q ∧
      Good d T (m*p*q) ∧ m*p*q ≤ N) : S.card ≤ 2*B := by
  rcases S.eq_empty_or_nonempty with rfl|⟨s,hs⟩
  · simp
  obtain ⟨p,q,hp,hq,_,he,hn⟩ := hS s hs
  have hmp := he.cofactor_ne _ _ hq rfl
  have hmq := he.cofactor_ne (m*q) _ hp (mul_right_comm ..)
  have hr : modulus d m T ≠ 0 := by
    rw [← pair_identity hp hq he]
    exact mul_ne_zero hmp hmq
  have hu : (modulus d m T).natAbs ≤ N^6 := by
    rw [← pair_identity hp hq he,Int.natAbs_mul,show N^6 = N^3*N^3 by ring]
    exact Nat.mul_le_mul
      (delta_bound hd ((Nat.le_mul_of_pos_right _ hq.pos).trans hn))
      (delta_bound hd ((Nat.le_mul_of_pos_right _ hp.pos).trans
        ((mul_right_comm ..).le.trans hn)))
  refine le_trans (b := (signedDivisors (modulus d m T)).card) ?_ ?_
  · choose! f g hf hg hv hgood _ using hS
    have eq (s : ℕ) (hs : s ∈ S) := pair_identity (hf s hs) (hg s hs) (hgood s hs)
    refine card_le_card_of_injOn (fun s => delta d (m*f s)) ?_ ?_
    · exact fun s hs => mem_signed hr ⟨_,(eq s hs).symm⟩
    intro x hx y hy hxy
    change delta d (m*f x) = delta d (m*f y) at hxy
    have hw := (eq x hx).trans (eq y hy).symm
    rw [hxy] at hw
    have hgxy := mul_left_cancel₀ ((hgood y hy).cofactor_ne _ _ (hg y hy) rfl) hw
    rw [delta_prime _ _ (hf x hx),delta_prime _ _ (hf y hy),add_left_inj] at hxy
    rw [delta_prime _ _ (hg x hx),delta_prime _ _ (hg y hy),add_left_inj] at hgxy
    have hf' : f x = f y := by exact_mod_cast mul_left_cancel₀ ha hxy
    have hg' : g x = g y := by exact_mod_cast mul_left_cancel₀ ha hgxy
    rw [hv x hx,hv y hy,hf',hg']
  · have hb := htau _ (Int.natAbs_pos.mpr hr) hu
    rw [two_mul]
    exact (card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans hb) (card_image_le.trans hb))

private noncomputable def single (S : Finset ℕ) (b : ℕ) :=
  S.filter fun s => ∃ p : ℕ, p.Prime ∧ s = b*p

private noncomputable def balanced (S : Finset ℕ) (b : ℕ) :=
  S.filter fun s => ∃ v : ℕ, 0 < v ∧ v ≤ b ∧ s = b*v

private noncomputable def paired (S : Finset ℕ) (d h b : ℕ) :=
  S.filter fun s => delta d (h*b) ≠ 0 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = b*p*q

/-- If the two-prime equation has no product term, then u = 1 and
the smaller prime is a short cofactor for the one-prime count. -/
private theorem degenerate {S : Finset ℕ} (hmem : s ∈ S)
    (hs : Squarefree s) (hc : s.Coprime h) (hg : Good d T (h*s))
    (hp : p.Prime) (hq : q.Prime) (he : s = u*p*q) (hz : delta d (h*u) = 0) :
    ∃ b : ℕ, 0 < b ∧ b^5 ≤ s^3 ∧ s ∈ single S b := by
  have hu : u ∣ s := ⟨p*q,he.trans (mul_assoc ..)⟩
  have hd := hg.reduced.of_dvd_left (hu.trans (dvd_mul_left ..))
  have h := coprime_delta (hs.squarefree_of_dvd hu) (hc.of_dvd_left hu) hd
  have hu' : u = 1 := by simpa [hz,Int.isCoprime_iff_nat_coprime] using h
  rw [hu',one_mul] at he
  have aux {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (he : s = a*b) (hle : a ≤ b) :
      ∃ r : ℕ, 0 < r ∧ r^5 ≤ s^3 ∧ s ∈ single S r := by
    refine ⟨a,ha.pos,?_,mem_filter.mpr ⟨hmem,b,hb,he⟩⟩
    calc
      _ ≤ a^(2*3) := Nat.pow_le_pow_right ha.pos (by decide)
      _ ≤ s^3 := by rw [pow_mul,sq,he]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) _
  rcases le_total p q with hl|hl
  · exact aux hp hq he hl
  · exact aux hq hp (he.trans (mul_comm ..)) hl

private theorem block_cover {S : Finset ℕ} (hmem : s ∈ S) (hs : Squarefree s)
    (hc : s.Coprime h) (hg : Good d T (h*s)) :
    ∃ b : ℕ, 0 < b ∧ b^5 ≤ s^3 ∧ s ∈ single S b ∪ balanced S b ∪ paired S d h b := by
  have put {b : ℕ} (hb : 0 < b) (hb' : b^5 ≤ s^3) (hm : s ∈ single S b) :
      ∃ b : ℕ, 0 < b ∧ b^5 ≤ s^3 ∧ s ∈ single S b ∪ balanced S b ∪ paired S d h b :=
    ⟨b,hb,hb',mem_union_left _ (mem_union_left _ hm)⟩
  have hs' : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  by_cases ho : s = 1
  · subst s
    exact ⟨1,one_pos,by simp,mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hmem,1,one_pos,le_rfl,by simp⟩))⟩
  by_cases hp : s.Prime
  · exact put one_pos (by rw [one_pow]; exact Nat.one_le_pow _ _ hs') (mem_filter.mpr ⟨hmem,s,hp,(one_mul _).symm⟩)
  rcases NumberTheory.Counting.pair_or_balanced (s := s) (by omega) hp with
    ⟨u,p,q,hu,hb,hp,hq,he⟩|⟨b,v,hv,hle,hb,he⟩
  · by_cases hz : delta d (h*u) = 0
    · obtain ⟨b,hb,hb',hm⟩ := degenerate hmem hs hc hg hp hq he hz
      exact put hb hb' hm
    exact ⟨u,hu,hb,mem_union_right _ (mem_filter.mpr ⟨hmem,hz,p,q,hp,hq,he⟩)⟩
  · exact ⟨b,hv.trans_le hle,hb,mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hmem,v,hv,hle,he⟩))⟩

variable {S : Finset ℕ}

/-- Count the squarefree parts for one fixed h and one fixed d.
K is any integer cutoff covering every fifth root of s³.
The two exceptional cases cost at most one solution each per index. -/
theorem block_card {K : ℕ} (hd : d ≤ N)
    (htau : ∀ a : ℕ, 0 < a → a ≤ N^6 → a.divisors.card ≤ B)
    (hS : ∀ s ∈ S, Squarefree s ∧ s.Coprime h ∧ Good d T (h*s) ∧ h*s ≤ N)
    (hK : ∀ s ∈ S, ∀ b : ℕ, b^5 ≤ s^3 → b ≤ K) :
    S.card ≤ K*(2+2*B) := by
  let R := fun b => single S b ∪ balanced S b ∪ paired S d h b
  have hcover : S ⊆ (Ioc 0 K).biUnion R := by
    intro s hs
    obtain ⟨sf,hc,hg,_⟩ := hS s hs
    obtain ⟨b,hb,hb',hm⟩ := block_cover hs sf hc hg
    exact mem_biUnion.mpr ⟨b,mem_Ioc.mpr ⟨hb,hK s hs b hb'⟩,hm⟩
  apply (card_le_card hcover).trans
  suffices h : ∀ b ∈ Ioc 0 K, (R b).card ≤ 2+2*B by
    simpa using (Ioc 0 K).card_biUnion_le_card_mul R _ h
  intro b _
  have hp : (single S b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,p,hp,rfl⟩ := mem_filter.mp hx
    obtain ⟨hy,q,hq,rfl⟩ := mem_filter.mp hy
    have he := (hS _ hx).2.2.1
    have he' := (hS _ hy).2.2.1
    rw [← mul_assoc] at he he'
    rw [prime_unique he he' hp hq]
  have hb : (balanced S b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,v,hv,hvb,rfl⟩ := mem_filter.mp hx
    obtain ⟨hy,w,hw,hwb,rfl⟩ := mem_filter.mp hy
    obtain ⟨sf,hc,he,_⟩ := hS _ hx
    have he' := (hS _ hy).2.2.1
    rw [← mul_assoc] at he he'
    have hdiv := dvd_mul_right b v
    rw [balanced_unique (sf.squarefree_of_dvd hdiv) (hc.of_dvd_left hdiv) hv hvb hw hwb he he']
  refine (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add hp hb)) ?_)
  by_cases ha : delta d (h*b) = 0
  · simp [paired,ha]
  apply pair_card (u := b) (T := T) hd ha htau
  intro x hx
  obtain ⟨hx,_,p,q,hp,hq,rfl⟩ := mem_filter.mp hx
  refine ⟨p,q,hp,hq,rfl,?_⟩
  simpa only [mul_assoc] using (hS _ hx).2.2

end ArithmeticDerivative.RationalFibers.PowerBound
