module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Four
import ArithmeticDerivative.Conjectures.Counterexamples
import Mathlib.Tactic.Primality

/-!
# The denominator 3125

The prefix 47058 has D(47058) = 47057. Its shifted equation gives
a sufficient subfamily for infinitude. The search in scripts/unit_preimages.gp
also covers other prefixes. The certificates here verify the individual hits.
-/

@[expose] public section
namespace ArithmeticDerivative.UnitPreimages

def InfinitelyMany47058Solutions : Prop := Set.Infinite {m : ℕ | 47058 * D m = m + 3125}

variable {m n d k : ℕ}

theorem Solution.rational (w : Solution n d k) :
    0 < (n : ℚ) / d ∧ Dq ((n : ℚ) / d) = 1 ∧ ¬∃ r : ℕ, (n : ℚ) / d = r := by
  have hn := w.hn
  have hd := Nat.zero_lt_of_lt w.hd
  refine ⟨by positivity,(solution_iff hn w.hd w.coprime).mpr ⟨k,w⟩,?_⟩
  rintro ⟨r,he⟩
  have hq := (div_eq_iff (by exact_mod_cast hd.ne' : (d:ℚ) ≠ 0)).mp he
  have he' : n = r*d := by exact_mod_cast hq
  exact w.hd.ne (w.coprime.symm.eq_one_of_dvd ⟨r, he'.trans (mul_comm _ _)⟩).symm

/-- In the shifted equation the extra restriction 5 ∤ m is automatic. -/
theorem not_five (he : 47058*D m = m+3125) : ¬5 ∣ m := by
  rintro ⟨n,rfl⟩
  rw [D_prime_mul (by decide : Nat.Prime 5)] at he
  by_cases hn : n = 0
  · simp [hn] at he
  nlinarith only [he, Nat.zero_le (D n), Nat.one_le_iff_ne_zero.mpr hn]

theorem prefix47058 : D 47058 = 47057 := by
  rw [show 47058 = 2*(3*(11*(23*31))) by decide,
    D_prime_mul Nat.prime_two, D_prime_mul Nat.prime_three,
    D_prime_mul (by decide : Nat.Prime 11), D_prime_mul (by decide : Nat.Prime 23),
    D_prime (by decide : Nat.Prime 31)]

theorem of_47058 : 47058*D m = m+3125 ↔ Solution (47058*m) 3125 1 := by
  constructor
  · intro he
    have hc := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (not_five he)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
    refine ⟨by positivity,by decide,?_,by rw [witness_denominator,mul_one],?_⟩
    · exact (show Nat.Coprime 47058 3125 by decide).mul_left (hc.symm.pow_right 5)
    rw [D_mul, prefix47058]
    omega
  · intro w
    have he := w.num
    rw [D_mul,prefix47058] at he
    omega

theorem of_infinite_47058 (h : InfinitelyMany47058Solutions) :
    InfinitelyManyNonIntegralUnitPreimages := by
  let f : ℕ → ℚ := fun m => ((47058*m : ℕ) : ℚ) / (3125 : ℕ)
  have hi : Function.Injective f := by
    intro m n he
    unfold f at he
    rw [div_left_inj₀ (by norm_num : ((3125:ℕ):ℚ) ≠ 0)] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 47058) (Rat.natCast_injective he)
  refine (Set.Infinite.image hi.injOn h).mono ?_
  rintro _ ⟨m,hm,rfl⟩
  exact (of_47058.mp hm).rational

/-- Numerators paired with their number of prime factors. -/
def examples3125 : List (ℕ × ℕ) :=
  [(1945086,5), (2067399114,6), (426672254657814,7),
   (2987814508535602914,8), (70267956844740833727468546,8),
   (6260012394093447419609609992674,8)]

private def derivativeList : List ℕ → ℕ
  | [] => 0
  | p :: ps => ps.prod + p * derivativeList ps

private theorem from_list {l : List ℕ} (hp : ∀ p ∈ l, Nat.Prime p)
    (hn : 0 < l.prod) (hc : l.prod.Coprime 3125) (he : derivativeList l = 3125+l.prod) :
    Solution l.prod 3125 1 ∧ l.prod.primeFactors.card = l.length := by
  have hd : D l.prod = derivativeList l := by
    clear hn hc he
    induction l with
    | nil => simp [derivativeList]
    | cons p ps ih =>
      obtain ⟨hpp,hps⟩ := List.forall_mem_cons.mp hp
      rw [List.prod_cons, D_prime_mul hpp, ih hps, derivativeList]
  have w : Solution l.prod 3125 1 :=
    ⟨hn,by decide,hc,by rw [witness_denominator,mul_one],by rw [hd,he,mul_one]⟩
  exact ⟨w,w.factor_count.symm.trans (Nat.primeFactorsList_unique rfl hp).length_eq.symm⟩

set_option maxHeartbeats 2000000 in
theorem verified3125 : ∀ e ∈ examples3125, Solution e.1 3125 1 ∧ e.1.primeFactors.card = e.2 := by
  unfold examples3125
  repeat' refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · refine from_list (l := [2,3,11,13,2267]) ?_ (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · refine from_list (l := [2,3,11,23,31,43933]) ?_ (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · refine from_list (l := [2,3,11,23,31,81707,110969]) ?_ (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · refine from_list (l := [2,3,7,79,109,631,2551,5132287]) ?_ (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · refine from_list (l := [2,3,11,23,31,47123,35470129,893363411]) ?_
      (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · refine from_list (l := [2,3,7,43,1823,196171,15172463,638822031301]) ?_
      (by decide +kernel) (by decide +kernel) rfl
    repeat' refine List.forall_mem_cons.mpr ⟨by primality,?_⟩
    exact List.forall_mem_nil _
  · exact List.forall_mem_nil _

end ArithmeticDerivative.UnitPreimages
