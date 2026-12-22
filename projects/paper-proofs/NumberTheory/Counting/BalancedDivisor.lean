module

public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A balanced divisor or a large pair of primes

Remove the prime powers of exponent at least two, writing their product
as a square times a cube. On the remaining part, either a large pair of
primes has a small cofactor, or a divisor between the square root and
the three-fifths power determines a complementary factor no larger than itself.
The second argument works even without squarefreeness.
-/

public section
namespace NumberTheory.Counting

variable {n s a b : ℕ}

/-- The primes occurring just once in n form s. The other factor is
written as a square times a cube so its reciprocal powers can be summed. -/
theorem square_cube_split (hn : 0 < n) :
    ∃ a c s : ℕ, 0 < a ∧ 0 < c ∧ 0 < s ∧ Squarefree s ∧
      s.Coprime (a^2*c^3) ∧ n = a^2*c^3*s := by
  obtain ⟨t,r,ht,hr,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  let c := t.gcd r
  let s := t / c
  let a := r / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left r ht
  have ht' : s*c = t := Nat.div_mul_cancel (Nat.gcd_dvd_left t r)
  have hr' : a*c = r := Nat.div_mul_cancel (Nat.gcd_dvd_right t r)
  have hsa : s.Coprime a := Nat.coprime_div_gcd_div_gcd hc
  obtain ⟨hsc,hs,_⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (s*c) by rwa [ht'])
  refine ⟨a,c,s,Nat.pos_of_mul_pos_right (hr'.symm ▸ hr),hc,
    Nat.pos_of_mul_pos_right (ht'.symm ▸ ht),hs,
    Nat.coprime_mul_iff_right.mpr ⟨hsa.pow_right _,hsc.pow_right _⟩,?_⟩
  rw [← he,← ht',← hr']
  ring

/-- Complementary factors respect the dual exponents 2/5 and 3/5. -/
private theorem complement (hs : 0 < s) (he : s = a*b) (ha : s^2 ≤ a^5) : b^5 ≤ s^3 := by
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  calc
    _ ≤ a^5*b^5 := Nat.mul_le_mul_right _ ha
    _ = s^2*s^3 := by rw [← mul_pow,← he,← pow_add]

/-- For a composite s, either s = upq with p,q prime and u small, or
s = bv with v ≤ b and b small. Small means the fifth power is at most s³. -/
theorem pair_or_balanced (hs : 1 < s) (hcom : ¬s.Prime) :
    (∃ u p q : ℕ, 0 < u ∧ u^5 ≤ s^3 ∧ p.Prime ∧ q.Prime ∧ s = u*p*q) ∨
    (∃ b v : ℕ, 0 < v ∧ v ≤ b ∧ b^5 ≤ s^3 ∧ s = b*v) := by
  classical
  have hs' : 0 < s := by omega
  have hex : ∃ a : ℕ, a ∣ s ∧ s^2 ≤ a^5 :=
    ⟨s,dvd_refl _,Nat.pow_le_pow_right hs' (by decide)⟩
  let a := Nat.find hex
  have ha : a ∣ s ∧ s^2 ≤ a^5 := Nat.find_spec hex
  have ha' := Nat.pos_of_dvd_of_pos ha.1 hs'
  obtain ⟨b,hab⟩ := ha.1
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hab ▸ hs' : 0 < a*b)
  by_cases h : a^5 ≤ s^3
  · right
    rcases le_total b a with hba|hab'
    · exact ⟨a,b,hb,hba,h,hab⟩
    · exact ⟨b,a,ha',hab',complement hs' hab ha.2,hab.trans (mul_comm ..)⟩
  -- If a overshoots, deleting any prime p from a gives (a/p)^5 < s².
  -- Thus every prime in a has p^5 > s.
  have large (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : s < p^5 := by
    have hl : (a/p)^5 < s^2 := lt_of_not_ge (fun he =>
      Nat.find_min hex (Nat.div_lt_self ha' hp.one_lt)
        ⟨(Nat.div_dvd_of_dvd hd).trans ha.1,he⟩)
    by_contra! hps
    apply h
    calc
      _ = (a/p)^5*p^5 := by rw [← mul_pow,Nat.div_mul_cancel hd]
      _ ≤ s^2*s := Nat.mul_le_mul hl.le hps
      _ = _ := by ring
  have hne : a ≠ 1 := by
    intro he
    apply h
    rw [he,one_pow]
    exact Nat.one_le_pow _ _ hs'
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hne
  have pick : ∃ q : ℕ, q.Prime ∧ p*q ∣ s ∧ s^2 ≤ (p*q)^5 := by
    by_cases he : a / p = 1
    · have hep : a = p := by simpa [he] using (Nat.div_mul_cancel hpa).symm
      have hbn : b ≠ 1 := by
        intro h1
        apply hcom
        rwa [hab,h1,mul_one,hep]
      obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hbn
      refine ⟨q,hq,by rw [hab,hep]; exact Nat.mul_dvd_mul_left _ hqb,ha.2.trans ?_⟩
      rw [hep]
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hq.pos) _
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd he
    have hpq : p*q ∣ a :=
      (Nat.mul_dvd_mul_left p hqd).trans (Nat.mul_div_cancel' hpa).dvd
    refine ⟨q,hq,hpq.trans ha.1,?_⟩
    rw [sq,mul_pow]
    exact Nat.mul_le_mul (large p hp hpa).le
      (large q hq ((dvd_mul_left ..).trans hpq)).le
  obtain ⟨q,hq,⟨u,hu⟩,hl⟩ := pick
  exact .inl ⟨u,p,q,Nat.pos_of_mul_pos_left (hu ▸ hs' : 0 < p*q*u),
    complement hs' hu hl,hp,hq,hu.trans (by ring)⟩

end NumberTheory.Counting
