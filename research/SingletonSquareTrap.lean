import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
namespace Erdos1103.SingletonSquareTrap

/-- Exact source predicate: repeated summands are included. -/
def SquarefreeSums (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Squarefree (a+b)

/-- Exact source extension predicate. -/
def LegalExtension (F : Finset ℕ) (t : ℕ) : Prop :=
  t ∉ F ∧ SquarefreeSums (insert t F)

/-- A finite family of real square obstructions: every m+k contains
    some nontrivial square, with no probability or sieve assumption. -/
def EvenShiftSquareTrap (m K : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K → ∃ d : ℕ, 1 < d ∧ d*d ∣ m+k

/-- A prime-square witness is an unconditional obstruction to
    squarefreeness, even when the integer itself is very large. -/
theorem not_squarefree_of_square_dvd {x d : ℕ}
    (hd : 1 < d) (h : d*d ∣ x) : ¬ Squarefree x := by
  intro hx
  have hu : IsUnit d := hx d h
  have heq : d = 1 := Nat.isUnit_iff.mp hu
  omega

/-- The even candidate branch is never a legal next term, for odd m. -/
theorem even_candidate_block {m t : ℕ}
    (ht : t%2=0) :
    ¬ LegalExtension {m} t := by
  intro hlegal
  have hsq : Squarefree (t+t) := hlegal.2 t (by simp) t (by simp)
  have h4 : 2*2 ∣ t+t := by omega
  exact not_squarefree_of_square_dvd (by decide) h4 hsq

/-- A shifted-square witness blocks the odd candidate t=m+2k. -/
theorem odd_candidate_block {m k d : ℕ}
    (hd : 1 < d) (h : d*d ∣ m+k) :
    ¬ LegalExtension {m} (m+2*k) := by
  intro hlegal
  have hsq : Squarefree (m+(m+2*k)) :=
    hlegal.2 m (by simp) (m+2*k) (by simp)
  have he : m+(m+2*k) = 2*(m+k) := by omega
  have hdiv : d*d ∣ m+(m+2*k) := by
    rw [he]
    exact dvd_mul_of_dvd_right h _
  exact not_squarefree_of_square_dvd hd hdiv hsq

/-- Every k-trap blocks an ENTIRE interval of length 2K+1 above
    a single odd seed m, not merely a sampled subsequence of terms. -/
theorem trap_forbids_all_next {m K : ℕ}
    (hm : m%2=1) (ht : EvenShiftSquareTrap m K) :
    ∀ t, m < t → t ≤ m+2*K+1 → ¬ LegalExtension {m} t := by
  intro t hmt hbound
  by_cases heven : t%2=0
  · exact even_candidate_block heven
  · have he : t%2=1 := by omega
    have hdelta : (t-m)%2=0 := by omega
    let k := (t-m)/2
    have h2k : t=m+2*k := by
      dsimp [k]
      omega
    have hk1 : 1≤k := by omega
    have hkK : k≤K := by omega
    obtain ⟨d,hd,hdiv⟩ := ht k hk1 hkK
    rw [h2k]
    exact odd_candidate_block hd hdiv


/-- The exact local admissibility predicate from the challenge: every
    prime-square modulus admits some residue not occupied by the prefix. -/
def Admissible (F : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ZMod (p^2),
    ∀ a ∈ F, (a : ZMod (p^2)) ≠ b

/-- Every squarefree singleton is admissible; zero is an available
    residue at every prime-square modulus. -/
theorem singleton_admissible_of_squarefree {m : ℕ}
    (hm : Squarefree m) : Admissible ({m} : Finset ℕ) := by
  intro p hp
  refine ⟨0, ?_⟩
  intro a ha
  have he : a = m := by simpa only [Finset.mem_singleton] using ha
  subst a
  intro hzero
  have hp2 : p*p ∣ m := by
    have hdiv : p^2 ∣ m :=
      (ZMod.natCast_eq_zero_iff m (p^2)).mp hzero
    simpa [pow_two] using hdiv
  exact (Nat.squarefree_iff_prime_squarefree.mp hm p hp) hp2

/-- A non-even prime is a legal singleton: 2m is squarefree.
    This is the exact repeated-summand requirement in the source. -/
theorem singleton_prime_legal {m : ℕ} (hp : m.Prime)
    (hodd : m % 2 = 1) : SquarefreeSums ({m} : Finset ℕ) := by
  intro a ha b hb
  have haa : a=m := by simpa only [Finset.mem_singleton] using ha
  have hbb : b=m := by simpa only [Finset.mem_singleton] using hb
  subst a
  subst b
  have hneq : 2 ≠ m := by omega
  have hc : (2:ℕ).Coprime m :=
    (Nat.coprime_primes Nat.prime_two hp).mpr hneq
  have hs : Squarefree (2*m) :=
    (Nat.squarefree_mul hc).mpr ⟨Nat.prime_two.squarefree,hp.squarefree⟩
  have he : m+m=2*m := by omega
  rw [he]
  exact hs

/-- Both local hypotheses are discharged for any odd prime singleton. -/
theorem singleton_prime_admissible_legal {m : ℕ} (hp : m.Prime)
    (hodd : m % 2 = 1) :
    SquarefreeSums ({m} : Finset ℕ) ∧
    Admissible ({m} : Finset ℕ) := by
  exact ⟨singleton_prime_legal hp hodd,
    singleton_admissible_of_squarefree hp.squarefree⟩

/-- The actual prime seed 47 sits immediately before three
    consecutive squareful shifted values 48,49,50. -/
theorem trap_47_three : EvenShiftSquareTrap 47 3 := by
  intro k hk hk3
  have hc : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with h | h | h
  · subst k
    exact ⟨2,by decide,by decide⟩
  · subst k
    exact ⟨7,by decide,by decide⟩
  · subst k
    exact ⟨5,by decide,by decide⟩

/-- The first compact genuine counterexample to any assertion that a
    legal admissible singleton must extend within seven steps. -/
theorem seven_step_gap_47 :
    SquarefreeSums ({47} : Finset ℕ) ∧
    Admissible ({47} : Finset ℕ) ∧
    ∀ t : ℕ, 47 < t → t ≤ 54 → ¬ LegalExtension {47} t := by
  obtain ⟨hs,ha⟩ := singleton_prime_admissible_legal
    (by norm_num : Nat.Prime 47) (by decide : 47%2=1)
  refine ⟨hs,ha,?_⟩
  exact trap_forbids_all_next (by decide : 47%2=1) trap_47_three

/-- A stronger exact compact fixture: 241 is prime and the next nine
    candidates are blocked by squares at 242,243,244,245. -/
theorem trap_241_four : EvenShiftSquareTrap 241 4 := by
  intro k hk hk4
  have hc : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hc with h | h | h | h
  · subst k; exact ⟨11,by decide,by decide⟩
  · subst k; exact ⟨3,by decide,by decide⟩
  · subst k; exact ⟨2,by decide,by decide⟩
  · subst k; exact ⟨7,by decide,by decide⟩

theorem nine_step_gap_241 :
    SquarefreeSums ({241} : Finset ℕ) ∧
    Admissible ({241} : Finset ℕ) ∧
    ∀ t : ℕ, 241 < t → t ≤ 250 → ¬ LegalExtension {241} t := by
  obtain ⟨hs,ha⟩ := singleton_prime_admissible_legal
    (by norm_num : Nat.Prime 241) (by decide : 241%2=1)
  exact ⟨hs,ha,
    trap_forbids_all_next (by decide : 241%2=1) trap_241_four⟩


/-- A coprime residue class carrying a genuine finite CRT trap.
    The congruences apply simultaneously to ONE seed m, not independently
    selected candidate residues. -/
def ResidueSquareTrap (r Q K : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K →
    ∃ d : ℕ, 1 < d ∧ d*d ∣ Q ∧ d*d ∣ r+k

/-- Membership in the CRT class preserves every square obstruction. -/
theorem square_trap_of_modEq {r Q m K : ℕ}
    (hCRT : ResidueSquareTrap r Q K)
    (hm : m ≡ r [MOD Q]) : EvenShiftSquareTrap m K := by
  intro k hk hkK
  obtain ⟨d,hd,hdQ,hdr⟩ := hCRT k hk hkK
  have hmod : m ≡ r [MOD d*d] := hm.of_dvd hdQ
  have hsum : m+k ≡ r+k [MOD d*d] := hmod.add_right k
  have hzero : r+k ≡ 0 [MOD d*d] :=
    Nat.modEq_zero_iff_dvd.mpr hdr
  exact ⟨d,hd,Nat.modEq_zero_iff_dvd.mp (hsum.trans hzero)⟩

/-- Dirichlet + a verified CRT residue gives arbitrarily large LEGAL
    singleton prime seeds with a certified missing extension interval.
    No assertion is made here that the CRT hypotheses hold for all K. -/
theorem prime_gaps_from_residue_trap {r Q K : ℕ}
    (hQ : Q ≠ 0) (hcop : r.Coprime Q)
    (hCRT : ResidueSquareTrap r Q K) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ m.Prime ∧
      SquarefreeSums ({m} : Finset ℕ) ∧
      Admissible ({m} : Finset ℕ) ∧
      (∀ t, m < t → t ≤ m+2*K+1 → ¬ LegalExtension {m} t) := by
  obtain ⟨m,hmB,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 2) hQ hcop
  have hm2 : 2 < m := by omega
  have hmOdd : m%2=1 := by
    rcases hprime.eq_two_or_odd with he | ho
    · omega
    · exact ho
  obtain ⟨hs,ha⟩ := singleton_prime_admissible_legal hprime hmOdd
  exact ⟨m,by omega,hprime,hs,ha,
    trap_forbids_all_next hmOdd (square_trap_of_modEq hCRT hmod)⟩

#print axioms square_trap_of_modEq
#print axioms prime_gaps_from_residue_trap

/-- Four prescribed square obstructions are synchronized by one residue
    modulo their genuine common square modulus; the class is coprime. -/
theorem residue_trap_241 : ResidueSquareTrap 241 213444 4 := by
  intro k hk hk4
  have hc : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hc with h | h | h | h
  · subst k; exact ⟨11,by decide,by decide,by decide⟩
  · subst k; exact ⟨3,by decide,by decide,by decide⟩
  · subst k; exact ⟨2,by decide,by decide,by decide⟩
  · subst k; exact ⟨7,by decide,by decide,by decide⟩

/-- UNCONDITIONAL: arbitrarily large prime singleton seeds with no
    legal extension within nine steps, via Mathlib's certified Dirichlet. -/
theorem arbitrarily_large_prime_nine_gaps (B : ℕ) :
    ∃ m : ℕ, B<m ∧ m.Prime ∧
      SquarefreeSums ({m} : Finset ℕ) ∧
      Admissible ({m} : Finset ℕ) ∧
      (∀ t, m<t → t≤m+9 → ¬ LegalExtension {m} t) := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    (prime_gaps_from_residue_trap
      (by decide : 213444 ≠ 0)
      (by decide : Nat.Coprime 241 213444) residue_trap_241 B)

/-- Five shifted squares use only four distinct prime-square moduli:
    the same factor 4 hits shifts 1 and 5. The admissible residue is
    therefore a genuine CRT compression, not an independent assignment. -/
theorem residue_trap_2887 : ResidueSquareTrap 2887 509796 5 := by
  intro k hk hk5
  have hc : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases hc with h | h | h | h | h
  · subst k; exact ⟨2,by decide,by decide,by decide⟩
  · subst k; exact ⟨3,by decide,by decide,by decide⟩
  · subst k; exact ⟨17,by decide,by decide,by decide⟩
  · subst k; exact ⟨7,by decide,by decide,by decide⟩
  · subst k; exact ⟨2,by decide,by decide,by decide⟩

/-- UNCONDITIONAL: arbitrarily large LEGAL admissible singleton prime
    seeds with a genuine gap of at least eleven integers. -/
theorem arbitrarily_large_prime_eleven_gaps (B : ℕ) :
    ∃ m : ℕ, B<m ∧ m.Prime ∧
      SquarefreeSums ({m} : Finset ℕ) ∧
      Admissible ({m} : Finset ℕ) ∧
      (∀ t, m<t → t≤m+11 → ¬ LegalExtension {m} t) := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    (prime_gaps_from_residue_trap
      (by decide : 509796 ≠ 0)
      (by decide : Nat.Coprime 2887 509796) residue_trap_2887 B)


/-- The overstrong proposed extension hypothesis: a bound on the
    *next* legal term depending only on the cardinality of the prefix.
    This is NOT the original Erdős #1103 assertion on infinite sequences. -/
def UniformSingletonGap (H : ℕ) : Prop :=
  ∀ m : ℕ, m.Prime → SquarefreeSums ({m} : Finset ℕ) →
    Admissible ({m} : Finset ℕ) →
    ∃ t : ℕ, m<t ∧ t≤m+H ∧ LegalExtension {m} t

/-- A verified CRT family for every K eliminates every uniform
    singleton-gap bound. The CRT-family existence is an explicit
    hypothesis here; Dirichlet's prime-progression step is fully proved. -/
theorem no_uniform_singleton_gap_of_crt_family
    (hfamily : ∀ K : ℕ, ∃ r Q : ℕ,
      Q ≠ 0 ∧ r.Coprime Q ∧ ResidueSquareTrap r Q K)
    (H : ℕ) : ¬ UniformSingletonGap H := by
  intro huni
  obtain ⟨r,Q,hQ,hcop,hCRT⟩ := hfamily H
  obtain ⟨m,hmB,hprime,hs,ha,hno⟩ :=
    prime_gaps_from_residue_trap hQ hcop hCRT (H+2)
  obtain ⟨t,hmt,htH,hlegal⟩ := huni m hprime hs ha
  exact hno t hmt (by omega) hlegal

#print axioms no_uniform_singleton_gap_of_crt_family
#print axioms residue_trap_241
#print axioms arbitrarily_large_prime_nine_gaps
#print axioms residue_trap_2887
#print axioms arbitrarily_large_prime_eleven_gaps
#print axioms singleton_admissible_of_squarefree
#print axioms singleton_prime_legal
#print axioms singleton_prime_admissible_legal
#print axioms trap_47_three
#print axioms seven_step_gap_47
#print axioms trap_241_four
#print axioms nine_step_gap_241
#print axioms not_squarefree_of_square_dvd
#print axioms even_candidate_block
#print axioms odd_candidate_block
#print axioms trap_forbids_all_next
end Erdos1103.SingletonSquareTrap
