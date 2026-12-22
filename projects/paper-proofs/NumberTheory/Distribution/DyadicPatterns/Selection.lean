module

public import NumberTheory.Distribution.DyadicPatterns.Offsets
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing distinct primes for all coarse offsets

Two rounds of grid refinement suffice. Color a finite pool of large
primes by the direction of the first interaction, with a third color
for no interaction. Use the original grid in the third case and the
first refinement in either of the other cases.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l u J H B p : ℕ}

def grid (l J : ℕ) := range (l*2^J+1)

theorem mem_grid {i : ℕ} : i ∈ grid l J ↔ i ≤ l*2^J := mem_range.trans Nat.lt_succ_iff

structure Selection (l u J H B : ℕ) where
  p : ℕ → ℕ
  f : Bool
  inj : Set.InjOn p ↑(grid l J)
  prime : ∀ i ∈ grid l J, (p i).Prime
  odd : ∀ i ∈ grid l J, 2 < p i
  big : ∀ i ∈ grid l J, l*2^H < p i
  bound : ∀ i ∈ grid l J, p i ≤ B
  directed : ∀ i ∈ grid l J, Directed l u (p i) J H f

theorem odd_unit (hp : p.Prime) (ho : 2 < p) : p.Coprime 2 :=
  (Nat.coprime_primes hp Nat.prime_two).mpr ho.ne'

private theorem primes_above (M n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ ∀ p ∈ s, p.Prime ∧ M < p := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max M (s.sup id)+1)
    have hn : p ∉ s := by
      intro he
      have : p ≤ s.sup id := le_sup (f := id) he
      omega
    refine ⟨insert p s,by rw [card_insert_of_notMem hn,hs],?_⟩
    simpa only [forall_mem_insert] using And.intro (And.intro hp (by omega : M < p)) h

private theorem index_pool (s : Finset ℕ) {n : ℕ} (h : n ≤ s.card) :
    ∃ p : ℕ → ℕ, Set.InjOn p ↑(range n) ∧ ∀ i ∈ range n, p i ∈ s := by
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin n) ≤ s.card by simpa using h)
  let p (i : ℕ) := if hi : i < n then f ⟨i,hi⟩ else 0
  refine ⟨p,?_,fun i hi => hf ⟨⟨i,mem_range.mp hi⟩,by simp [p,mem_range.mp hi]⟩⟩
  intro i hi j hj he
  simp only [p,dite_eq_left (mem_range.mp hi),dite_eq_left (mem_range.mp hj)] at he
  exact congrArg Fin.val (f.injective he)

/-- A fixed pool of primes suffices for every multiplier that is a
power of two. Both the grid and the primes may depend on the multiplier. -/
theorem select (l J₀ : ℕ) (next : ℕ → ℕ) (hn : ∀ j, j ≤ next j) :
    ∃ B : ℕ, ∀ k : ℕ, ∃ J ∈ ({J₀,next J₀} : Finset ℕ),
      Nonempty (Selection l (2^k) J (next J) B) := by
  classical
  let J₁ := next J₀
  let J₂ := next J₁
  let L := l*2^J₁+1
  obtain ⟨s,hs,hp⟩ := primes_above (2+2*(l*2^J₂)) (3*L)
  refine ⟨s.sup id,fun k => ?_⟩
  let j (c : Option Bool) := if c.isSome then J₁ else J₀
  have hc (p : ℕ) : ∃ c : Option Bool, p ∈ s → Directed l (2^k) p (j c) (next (j c))
      (c.getD false) := by
    by_cases he : p ∈ s
    · by_cases hm : Meets l (2^k) p J₁
      · obtain ⟨hp',hb⟩ := hp p he
        have ho := odd_unit hp' (by omega)
        obtain ⟨f,hf⟩ := directed_hit (hn J₁) (by change 2*(l*2^J₂) < p; omega)
          (ho.pow_right k) ho hp'.one_lt hm
        exact ⟨some f,fun _ => hf⟩
      exact ⟨none,fun _ => directed_empty (hn J₀) hm _⟩
    exact ⟨none,fun h => (he h).elim⟩
  choose color hcolor using hc
  obtain ⟨c,_,ht⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := s) (f := color) (n := L) (t := univ) (fun _ _ => mem_univ _) univ_nonempty
    (by simp [hs])
  have hm : j c ∈ ({J₀,next J₀} : Finset ℕ) := by cases c <;> simp [j,J₁]
  have hj : j c ≤ J₁ := by cases c <;> simp [j,J₁,hn]
  have hj' : next (j c) ≤ J₂ := by cases c <;> simp [j,J₁,J₂,hn]
  have hL : l*2^(j c)+1 ≤ L :=
    Nat.succ_le_succ (Nat.mul_le_mul_left l (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨p,hI,hq⟩ := index_pool _ (hL.trans ht)
  have hd i (hi : i ∈ grid l (j c)) := mem_filter.mp (hq i hi)
  have h' i (hi : i ∈ grid l (j c)) := hp _ (hd i hi).1
  refine ⟨j c,hm,⟨⟨p,c.getD false,hI,fun i hi => (h' i hi).1,?_,?_,
    fun i hi => le_sup (f := id) (hd i hi).1,?_⟩⟩⟩
  · intro i hi
    have := (h' i hi).2
    omega
  · intro i hi
    have := (h' i hi).2
    have := Nat.mul_le_mul_left l (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
    omega
  intro i hi
  have h := hcolor _ (hd i hi).1
  rwa [(hd i hi).2] at h

end NumberTheory.Distribution.DyadicPatterns
