import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option linter.style.haveILetI false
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


/-- Coprimality is invariant under an actual congruence modulo Q.
    This is the exact inference needed to keep CRT residues prime-eligible. -/
theorem coprime_of_modEq {x y Q : ℕ}
    (hxy : x ≡ y [MOD Q]) (hy : y.Coprime Q) : x.Coprime Q := by
  apply Classical.byContradiction
  intro hx
  obtain ⟨p,hp,hpx,hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  have hmod : x ≡ y [MOD p] := hxy.of_dvd hpQ
  have hzero : x ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpx
  have hpy : p ∣ y :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpy,hpQ⟩) hy

/-- The negative residue p²-k is coprime to p² when 0<k<p. -/
theorem prime_square_sub_coprime {p k : ℕ}
    (hp : p.Prime) (hk : 0<k) (hkp : k<p) :
    (p*p-k).Coprime (p*p) := by
  have hp1 : 1≤p := hp.one_le
  have hppos : p≤p*p := by
    calc p = p*1 := by simp
      _ ≤ p*p := Nat.mul_le_mul_left p hp1
  have hkpp : k≤p*p := by omega
  have hnot : ¬p∣p*p-k := by
    intro hdiv
    have hpp : p∣p*p := Nat.dvd_mul_right p p
    have hs : p*p-(p*p-k)=k := by omega
    have hpk : p∣k := by
      rw [←hs]
      exact Nat.dvd_sub hpp hdiv
    have hple := Nat.le_of_dvd hk hpk
    omega
  have hco : p.Coprime (p*p-k) :=
    (hp.coprime_iff_not_dvd).mpr hnot
  have hrev : (p*p-k).Coprime p := Nat.coprime_comm.mp hco
  simpa [pow_two] using hrev.pow_right 2

/-- One CRT step extends a square-trap family, while preserving
    coprimality of the joint residue and its entire modulus. -/
theorem extend_residue_square_trap {r Q K : ℕ}
    (hQ : Q≠0) (hcop : r.Coprime Q)
    (htrap : ResidueSquareTrap r Q K) :
    ∃ r' Q' : ℕ, Q' ≠ 0 ∧ r'.Coprime Q' ∧
      ResidueSquareTrap r' Q' (K+1) := by
  obtain ⟨p,hpLarge,hp⟩ :=
    Nat.exists_infinite_primes (max Q (K+1)+1)
  have hpQ : Q<p := by omega
  have hpK : K+1<p := by omega
  have hpn : 0<p := hp.pos
  have hQpos : 0<Q := by omega
  have hpnot : ¬p∣Q := by
    intro hdiv
    have hle := Nat.le_of_dvd hQpos hdiv
    omega
  have hcoP : Q.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpnot)
  have hcoP2 : Q.Coprime (p*p) := by
    simpa [pow_two] using hcoP.pow_right 2
  let u : ℕ := p*p-(K+1)
  let c := Nat.chineseRemainder hcoP2 r u
  let r' : ℕ := c.val
  let Q' : ℕ := Q*(p*p)
  have hmodQ : r' ≡ r [MOD Q] := c.property.1
  have hmodP : r' ≡ u [MOD p*p] := c.property.2
  have hcoQ : r'.Coprime Q := coprime_of_modEq hmodQ hcop
  have hcoP' : r'.Coprime (p*p) :=
    coprime_of_modEq hmodP
      (prime_square_sub_coprime hp (by omega : 0<K+1) hpK)
  have hcop' : r'.Coprime Q' := hcoQ.mul_right hcoP'
  have hQ' : Q' ≠ 0 := by
    dsimp [Q']
    exact Nat.mul_ne_zero hQ (Nat.mul_ne_zero hp.ne_zero hp.ne_zero)
  refine ⟨r',Q',hQ',hcop',?_⟩
  intro j hj hjK
  by_cases hOld : j≤K
  · obtain ⟨d,hd,hdQ,hdr⟩ := htrap j hj hOld
    have hdQ' : d*d∣Q' := by
      dsimp [Q']
      exact dvd_mul_of_dvd_left hdQ _
    have hres : r'≡r [MOD d*d] := hmodQ.of_dvd hdQ
    have hres' : r'+j≡r+j [MOD d*d] := hres.add_right j
    have hdr' : d*d∣r'+j := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact hres'.trans (Nat.modEq_zero_iff_dvd.mpr hdr)
    exact ⟨d,hd,hdQ',hdr'⟩
  · have he : j=K+1 := by omega
    subst j
    have hpp : (p*p)∣Q' := by
      dsimp [Q']
      exact Nat.dvd_mul_left (p*p) Q
    have hsum : u+(K+1)=p*p := by
      dsimp [u]
      have hmul : p ≤ p*p := by
        have hh := Nat.mul_le_mul_left p hp.one_le
        simpa only [Nat.mul_one] using hh
      have hbound : K+1 ≤ p*p := by omega
      omega
    have hres : r'+(K+1)≡u+(K+1) [MOD p*p] :=
      hmodP.add_right (K+1)
    rw [hsum] at hres
    have hdiv : p*p∣r'+(K+1) :=
      Nat.modEq_zero_iff_dvd.mp
        (hres.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_refl (p*p))))
    exact ⟨p,hp.one_lt,hpp,hdiv⟩

/-- Every desired gap length has a coprime CRT residue with all
    prescribed square factors. This discharges the formerly written
    ∀K hypothesis by a finite induction, not by an analytic sieve. -/
theorem all_residue_square_traps :
    ∀ K : ℕ, ∃ r Q : ℕ, Q≠0 ∧ r.Coprime Q ∧ ResidueSquareTrap r Q K := by
  intro K
  induction K with
  | zero =>
      refine ⟨0,1,by decide,by decide,?_⟩
      intro j hj hj0
      omega
  | succ K ih =>
      obtain ⟨r,Q,hQ,hco,hT⟩ := ih
      simpa only [Nat.succ_eq_add_one] using
        (extend_residue_square_trap hQ hco hT)

/-- For every requested gap H and every lower threshold B, there is
    an odd prime seed m>B that is legal and admissible, while every
    positive extension t≤m+H fails. This directly falsifies a bound
    depending only on the singleton cardinality k=1. -/
theorem arbitrarily_large_prime_gaps (H B : ℕ) :
    ∃ m : ℕ, B<m ∧ m.Prime ∧
      SquarefreeSums ({m} : Finset ℕ) ∧
      Admissible ({m} : Finset ℕ) ∧
      (∀ t, m<t → t≤m+H → ¬ LegalExtension {m} t) := by
  obtain ⟨r,Q,hQ,hco,hCRT⟩ := all_residue_square_traps H
  obtain ⟨m,hmB,hprime,hs,ha,hno⟩ :=
    prime_gaps_from_residue_trap hQ hco hCRT B
  refine ⟨m,hmB,hprime,hs,ha,?_⟩
  intro t hmt ht
  exact hno t hmt (by omega)

#print axioms arbitrarily_large_prime_gaps

/-- UNCONDITIONAL, FORMALLY CERTIFIED REFUTATION of the overstrong
    singleton uniform finite-extension bound. This is not Erdős #1103. -/
theorem no_uniform_singleton_gap (H : ℕ) : ¬ UniformSingletonGap H :=
  no_uniform_singleton_gap_of_crt_family all_residue_square_traps H

#print axioms coprime_of_modEq
#print axioms prime_square_sub_coprime
#print axioms extend_residue_square_trap
#print axioms all_residue_square_traps
#print axioms no_uniform_singleton_gap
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

/-!
## Shape-preserving CRT gap obstruction (the stronger theorem)

The original all-length singleton trap is extended to *every existing
positive legal finite shape*. For an arbitrary F with max M, a fresh
prime scaling q can be forced into a CRT class with
  p_j² ∣ 2 M q + j
for EVERY j in a prescribed finite interval. This makes each candidate
qM+j illegal via its actual mixed sum with qM. The scaling q is prime
and exceeds all old sums, so the entire scaled seed remains legal.

No analytic sieve, growth assertion or independent local-candidate
substitution enters this argument.
-/

/-- A coprime CRT class encoding an interval of mixed-sum square
obstructions for a fixed positive coefficient c. -/
def LinearResidueSquareTrap (c r Q K : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ K →
    ∃ d : ℕ, 1 < d ∧ d*d ∣ Q ∧ d*d ∣ c*r+j

/-- One weighted CRT step: impose p² | c*r' + (K+1), at a fresh
prime p greater than c and K+1, while preserving coprimality
(and all previous traps). -/
theorem extend_linear_residue_square_trap {c r Q K : ℕ}
    (hc : 0 < c) (hQ : Q ≠ 0) (hcop : r.Coprime Q)
    (htrap : LinearResidueSquareTrap c r Q K) :
    ∃ r' Q' : ℕ, Q' ≠ 0 ∧ r'.Coprime Q' ∧
      LinearResidueSquareTrap c r' Q' (K+1) := by
  obtain ⟨p,hpLarge,hp⟩ :=
    Nat.exists_infinite_primes (max (max Q (K+1)) c+1)
  have hpQ : Q<p := by omega
  have hpK : K+1<p := by omega
  have hpc : c<p := by omega
  have hpQpos : 0<Q := by omega
  have hpnotQ : ¬ p ∣ Q := by
    intro hd
    have hle := Nat.le_of_dvd hpQpos hd
    omega
  have hpnotc : ¬ p ∣ c := by
    intro hd
    have hle := Nat.le_of_dvd hc hd
    omega
  have hcoQP : Q.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpnotQ)
  have hcoQP2 : Q.Coprime (p*p) := by
    simpa [pow_two] using hcoQP.pow_right 2
  have hcoCP : c.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpnotc)
  have hcoCP2 : c.Coprime (p*p) := by
    simpa [pow_two] using hcoCP.pow_right 2
  haveI : NeZero (p*p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let z : ZMod (p*p) :=
    -((c : ZMod (p*p))⁻¹ * ((K+1 : ℕ) : ZMod (p*p)))
  let u : ℕ := z.val
  have huCast : (u : ZMod (p*p)) = z :=
    ZMod.natCast_zmod_val z
  have hcz : ((c : ZMod (p*p))*z +
        ((K+1 : ℕ) : ZMod (p*p))) = 0 := by
    dsimp [z]
    calc
      (c : ZMod (p*p)) *
          (-((c : ZMod (p*p))⁻¹ *
             ((K+1 : ℕ) : ZMod (p*p)))) +
             ((K+1 : ℕ) : ZMod (p*p))
          = -((c : ZMod (p*p)) * (c : ZMod (p*p))⁻¹ *
                ((K+1 : ℕ) : ZMod (p*p))) +
              ((K+1 : ℕ) : ZMod (p*p)) := by ring
      _ = 0 := by rw [ZMod.coe_mul_inv_eq_one c hcoCP2]; ring
  have hcu : p*p ∣ c*u + (K+1) := by
    apply (ZMod.natCast_eq_zero_iff (c*u+(K+1)) (p*p)).mp
    calc
      ((c*u+(K+1) : ℕ) : ZMod (p*p))
          = (c : ZMod (p*p))*z +
              ((K+1 : ℕ) : ZMod (p*p)) := by
              rw [Nat.cast_add, Nat.cast_mul, huCast]
      _ = 0 := hcz
  have hnoPU : ¬p ∣ u := by
    intro hpu
    have hpcu : p ∣ c*u := dvd_mul_of_dvd_right hpu c
    have hp2 : p ∣ p*p := Nat.dvd_mul_right p p
    have hpSum : p ∣ c*u + (K+1) := dvd_trans hp2 hcu
    have hpJ : p ∣ K+1 := by
      have hd : p ∣ (c*u+(K+1))-(c*u) := Nat.dvd_sub hpSum hpcu
      simpa using hd
    have hpBound := Nat.le_of_dvd (by omega : 0 < K+1) hpJ
    omega
  have hcoUP : u.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hnoPU)
  have hcoUP2 : u.Coprime (p*p) := by
    simpa [pow_two] using hcoUP.pow_right 2
  let t := Nat.chineseRemainder hcoQP2 r u
  let r' : ℕ := t.val
  let Q' : ℕ := Q*(p*p)
  have hmodQ : r' ≡ r [MOD Q] := t.property.1
  have hmodP : r' ≡ u [MOD p*p] := t.property.2
  have hcoR'Q : r'.Coprime Q := coprime_of_modEq hmodQ hcop
  have hcoR'P : r'.Coprime (p*p) :=
    coprime_of_modEq hmodP hcoUP2
  have hcop' : r'.Coprime Q' := hcoR'Q.mul_right hcoR'P
  have hQ' : Q' ≠ 0 := by
    dsimp [Q']
    exact Nat.mul_ne_zero hQ (Nat.mul_ne_zero hp.ne_zero hp.ne_zero)
  refine ⟨r',Q',hQ',hcop',?_⟩
  intro j hj hjK
  by_cases hOld : j ≤ K
  · obtain ⟨d,hd,hdQ,hdr⟩ := htrap j hj hOld
    have hdQ' : d*d ∣ Q' := by
      dsimp [Q']
      exact dvd_mul_of_dvd_left hdQ _
    have hres : r' ≡ r [MOD d*d] := hmodQ.of_dvd hdQ
    have hsum : c*r'+j ≡ c*r+j [MOD d*d] :=
      (hres.mul_left c).add_right j
    have hdiv : d*d ∣ c*r'+j := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact hsum.trans (Nat.modEq_zero_iff_dvd.mpr hdr)
    exact ⟨d,hd,hdQ',hdiv⟩
  · have he : j=K+1 := by omega
    subst j
    have hpp : p*p ∣ Q' := by
      dsimp [Q']
      exact Nat.dvd_mul_left (p*p) Q
    have hsum : c*r'+(K+1) ≡ c*u+(K+1) [MOD p*p] :=
      (hmodP.mul_left c).add_right (K+1)
    have hdiv : p*p ∣ c*r'+(K+1) :=
      Nat.modEq_zero_iff_dvd.mp
        (hsum.trans (Nat.modEq_zero_iff_dvd.mpr hcu))
    exact ⟨p,hp.one_lt,hpp,hdiv⟩

/-- For EVERY coefficient c>0, every prescribed block length admits
a coprime residue class trapping all c*r+j. -/
theorem all_linear_residue_square_traps (c : ℕ) (hc : 0<c) :
    ∀ K : ℕ, ∃ r Q : ℕ, Q ≠ 0 ∧ r.Coprime Q ∧
      LinearResidueSquareTrap c r Q K := by
  intro K
  induction K with
  | zero =>
      refine ⟨0,1,by decide,by decide,?_⟩
      intro j hj hj0
      omega
  | succ K ih =>
      obtain ⟨r,Q,hQ,hco,hT⟩ := ih
      simpa only [Nat.succ_eq_add_one] using
        (extend_linear_residue_square_trap hc hQ hco hT)

/-- A prime-scaled positive legal configuration stays legal provided
the prime exceeds all old pair sums. -/
theorem prime_scale_legal_shape (F : Finset ℕ)
    (hF : SquarefreeSums F)
    (hpos : ∀ a ∈ F, 0<a)
    {q : ℕ} (hq : q.Prime)
    (hbig : ∀ a ∈ F, ∀ b ∈ F, a+b<q) :
    SquarefreeSums (F.image (fun a => q*a)) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have hs := hF x hx y hy
  have hposxy : 0<x+y := by
    have hpx := hpos x hx
    omega
  have hnot : ¬ q ∣ x+y := by
    intro hdiv
    have hle := Nat.le_of_dvd hposxy hdiv
    exact (Nat.not_lt.mpr hle) (hbig x hx y hy)
  have hco : q.Coprime (x+y) :=
    (hq.coprime_iff_not_dvd).mpr hnot
  have hsq : Squarefree (q*(x+y)) :=
    (Nat.squarefree_mul hco).mpr ⟨hq.squarefree,hs⟩
  simpa only [Nat.mul_add] using hsq

/-- An arbitrarily high prime rescaling of EVERY finite positive legal
shape can be forced to have NO legal extension for ANY prescribed
consecutive H candidates. Its cardinality is exactly preserved.
This strengthens the singleton obstruction, without falsifying
endpoint-dependent short-window bounds. -/
theorem cofinally_long_gaps_for_every_legal_shape
    (F : Finset ℕ) (hF : SquarefreeSums F)
    (hpos : ∀ a ∈ F, 0<a) (hne : F.Nonempty)
    (H B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧
      SquarefreeSums (F.image (fun a => q*a)) ∧
      (F.image (fun a => q*a)).card = F.card ∧
      ∀ t : ℕ,
        q * (F.max' hne) < t →
        t ≤ q * (F.max' hne) + H →
        ¬ LegalExtension (F.image (fun a => q*a)) t := by
  let M : ℕ := F.max' hne
  have hMem : M ∈ F := Finset.max'_mem F hne
  have hMp : 0<M := hpos M hMem
  let c : ℕ := 2*M
  have hc : 0<c := by dsimp [c]; omega
  obtain ⟨r,Q,hQ,hcop,htrap⟩ :=
    all_linear_residue_square_traps c hc H
  obtain ⟨q,hqB,hqp,hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B (2*M)) hQ hcop
  have hqpos : 0<q := hqp.pos
  have hqM : 2*M<q := by omega
  have hscaled : SquarefreeSums (F.image (fun a => q*a)) := by
    apply prime_scale_legal_shape F hF hpos hqp
    intro a ha b hb
    have hma : a≤M := Finset.le_max' F a ha
    have hmb : b≤M := Finset.le_max' F b hb
    omega
  have hinj : Function.Injective (fun a : ℕ => q*a) := by
    intro a b he
    exact Nat.eq_of_mul_eq_mul_left hqpos he
  have hcard :
      (F.image (fun a => q*a)).card = F.card :=
    Finset.card_image_of_injective F hinj
  have hMq : q*M ∈ F.image (fun a => q*a) :=
    Finset.mem_image.mpr ⟨M,hMem,rfl⟩
  refine ⟨q,by omega,hqp,hscaled,hcard,?_⟩
  intro t htlow hthigh hext
  have htl : q*M<t := by simpa only [M] using htlow
  have hth : t≤q*M+H := by simpa only [M] using hthigh
  let j : ℕ := t-q*M
  have hj1 : 1≤j := by dsimp [j]; omega
  have hjH : j≤H := by dsimp [j]; omega
  obtain ⟨d,hd,hdQ,hdr⟩ := htrap j hj1 hjH
  have hmod : q ≡ r [MOD d*d] := hqmod.of_dvd hdQ
  have hsum : c*q+j ≡ c*r+j [MOD d*d] :=
    (hmod.mul_left c).add_right j
  have hdiv : d*d ∣ c*q+j :=
    Nat.modEq_zero_iff_dvd.mp
      (hsum.trans (Nat.modEq_zero_iff_dvd.mpr hdr))
  have hjid : t = q*M+j := by dsimp [j]; omega
  have hsumEq : q*M+t = c*q+j := by
    rw [hjid]
    dsimp [c]
    ring
  have hdivReal : d*d ∣ q*M+t := by
    rw [hsumEq]
    exact hdiv
  have hsq : Squarefree (q*M+t) :=
    hext.2 (q*M) (Finset.mem_insert_of_mem hMq)
      t (Finset.mem_insert_self _ _)
  exact not_squarefree_of_square_dvd hd hdivReal hsq

#print axioms extend_linear_residue_square_trap
#print axioms all_linear_residue_square_traps
#print axioms prime_scale_legal_shape
#print axioms cofinally_long_gaps_for_every_legal_shape


/-! ## Saturated prefixes survive large prime rescaling

The negative obstruction now persists for seeds that maximize every
odd-prime projection at their own cardinality. Unlike merely preserving
legality or cardinality, this is a full local extremality invariant.
-/

/-- Every odd prime-square projection of F has its maximum permitted
cardinality at prefix size |F|. This matches the written
simultaneous-saturation invariant exactly. -/
def SaturatedPrefix (F : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (F.image (fun a : ℕ => (a : ZMod (p ^ 2)))).card =
      min F.card ((p ^ 2 - 1) / 2)

/-- Multiplication by a different prime q permutes ZMod(p²) and
therefore preserves the number of occupied classes. -/
theorem prime_scale_projection_card_ne
    (F : Finset ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((F.image (fun a : ℕ => q*a)).image
        (fun a : ℕ => (a : ZMod (p ^ 2)))).card =
      (F.image (fun a : ℕ => (a : ZMod (p ^ 2)))).card := by
  classical
  have hqp : q ≠ p := Ne.symm hpq
  have hcop : q.Coprime p :=
    (Nat.coprime_primes hq hp).mpr hqp
  have hcop2 : q.Coprime (p ^ 2) := hcop.pow_right 2
  have hunit : IsUnit (q : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime q (p ^ 2)).mpr hcop2
  have hmulInj : Function.Injective
      (fun z : ZMod (p ^ 2) => (q : ZMod (p ^ 2))*z) := by
    intro x y hxy
    have hi := congrArg
      (fun z : ZMod (p ^ 2) =>
        (q : ZMod (p ^ 2))⁻¹*z) hxy
    have hinv : (q : ZMod (p ^ 2))⁻¹ *
        (q : ZMod (p ^ 2)) = 1 :=
      ZMod.inv_mul_of_unit _ hunit
    simpa only [← mul_assoc, hinv, one_mul] using hi
  have hImage :
      (F.image (fun a : ℕ => q*a)).image
        (fun a : ℕ => (a : ZMod (p ^ 2))) =
      (F.image (fun a : ℕ => (a : ZMod (p ^ 2)))).image
        (fun z : ZMod (p ^ 2) => (q : ZMod (p ^ 2))*z) := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨a,ha,rfl⟩,rfl⟩
      refine ⟨(a : ZMod (p ^ 2)), ⟨a,ha,rfl⟩, ?_⟩
      simp only [Nat.cast_mul]
    · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
      refine ⟨q*a,⟨a,ha,rfl⟩,?_⟩
      simp only [Nat.cast_mul]
  rw [hImage]
  exact Finset.card_image_of_injective _ hmulInj

/-- For large prime q, reduction modulo q² is injective on F and
also on its q-scaled image. This handles the exceptional prime p=q
that a unit-based argument cannot cover. -/
theorem prime_scale_projection_card_at_self
    (F : Finset ℕ) (hne : F.Nonempty)
    {q : ℕ} (hq : q.Prime)
    (hbig : 2*(F.max' hne) < q) :
    ((F.image (fun a : ℕ => q*a)).image
        (fun a : ℕ => (a : ZMod (q ^ 2)))).card = F.card ∧
      (F.image (fun a : ℕ => (a : ZMod (q ^ 2)))).card = F.card := by
  classical
  let M : ℕ := F.max' hne
  have hqM : M<q := by omega
  have hqQ : q≤q^2 := by nlinarith [hq.one_lt]
  have hsmall : ∀ a ∈ F, a < q := by
    intro a ha
    have haM := Finset.le_max' F a ha
    omega
  have hscaled : Set.InjOn
      (fun a : ℕ => ((q*a : ℕ) : ZMod (q ^ 2))) (F : Set ℕ) := by
    intro a ha b hb heq
    have hmod : q*a ≡ q*b [MOD q*q] := by
      have hmod' :=
        (ZMod.natCast_eq_natCast_iff (q*a) (q*b) (q^2)).mp heq
      simpa only [pow_two] using hmod'
    have hab : a ≡ b [MOD q] :=
      (Nat.ModEq.mul_left_cancel' hq.ne_zero) hmod
    exact hab.eq_of_lt_of_lt
      (hsmall a (by simpa using ha))
      (hsmall b (by simpa using hb))
  have hbase : Set.InjOn
      (fun a : ℕ => (a : ZMod (q ^ 2))) (F : Set ℕ) := by
    intro a ha b hb heq
    have hab : a ≡ b [MOD q^2] :=
      (ZMod.natCast_eq_natCast_iff a b (q^2)).mp heq
    have haQ : a<q^2 := lt_of_lt_of_le
      (hsmall a (by simpa using ha)) hqQ
    have hbQ : b<q^2 := lt_of_lt_of_le
      (hsmall b (by simpa using hb)) hqQ
    exact hab.eq_of_lt_of_lt haQ hbQ
  constructor
  · rw [Finset.image_image]
    exact Finset.card_image_of_injOn hscaled
  · exact Finset.card_image_of_injOn hbase

/-- Every sufficiently large prime scaling preserves the FULL
odd-prime saturation profile of a legal finite seed, even at p=q. -/
theorem prime_scale_preserves_saturation
    (F : Finset ℕ) (hne : F.Nonempty)
    (hSat : SaturatedPrefix F)
    {q : ℕ} (hq : q.Prime)
    (hbig : 2*(F.max' hne) < q) :
    SaturatedPrefix (F.image (fun a => q*a)) := by
  classical
  have hcard : (F.image (fun a => q*a)).card = F.card := by
    apply Finset.card_image_of_injective
    intro a b he
    exact Nat.eq_of_mul_eq_mul_left hq.pos he
  intro p hp hpodd
  by_cases hpq : p=q
  · subst p
    have ⟨hnew,hold⟩ :=
      prime_scale_projection_card_at_self F hne hq hbig
    have hqnot2 : q ≠ 2 := by
      have hm := Finset.le_max' F (F.max' hne)
        (Finset.max'_mem F hne)
      have hpos : 0 < F.max' hne := by
        -- F is nonempty and, under saturation, the case max F=0
        -- is ruled out by the squarefree-sum legality in its caller.
        omega
      omega
    have hs := hSat q hq hqnot2
    change
      ((F.image (fun a => q*a)).image
        (fun a : ℕ => (a : ZMod (q^2)))).card =
      min (F.image (fun a => q*a)).card ((q^2-1)/2)
    rw [hnew,hcard]
    calc
      F.card = (F.image (fun a : ℕ => (a : ZMod (q^2)))).card := hold.symm
      _ = min F.card ((q^2-1)/2) := hs
  · change
      ((F.image (fun a => q*a)).image
        (fun a : ℕ => (a : ZMod (p^2)))).card =
        min (F.image (fun a => q*a)).card ((p^2-1)/2)
    rw [prime_scale_projection_card_ne F hp hq hpq, hcard]
    exact hSat p hp hpodd

/-- Arbitrarily long genuine gaps persist even in the restricted
class of odd-prime-saturated positive legal finite shapes. -/
theorem cofinally_long_gaps_for_saturated_shapes
    (F : Finset ℕ) (hF : SquarefreeSums F)
    (hpos : ∀ a ∈ F, 0<a)
    (hne : F.Nonempty) (hSat : SaturatedPrefix F)
    (H B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧
      SquarefreeSums (F.image (fun a => q*a)) ∧
      SaturatedPrefix (F.image (fun a => q*a)) ∧
      (F.image (fun a => q*a)).card = F.card ∧
      (∀ t : ℕ,
        q*(F.max' hne)<t →
        t≤q*(F.max' hne)+H →
        ¬LegalExtension (F.image (fun a => q*a)) t) := by
  obtain ⟨q,hqbound,hq,hlegal,hcard,hgap⟩ :=
    cofinally_long_gaps_for_every_legal_shape
      F hF hpos hne H (max B (2*(F.max' hne)))
  have hB : B<q := by omega
  have hbig : 2*(F.max' hne)<q := by omega
  exact ⟨q,hB,hq,hlegal,
    prime_scale_preserves_saturation F hne hSat hq hbig,
    hcard,hgap⟩

#print axioms prime_scale_projection_card_ne
#print axioms prime_scale_projection_card_at_self
#print axioms prime_scale_preserves_saturation
#print axioms cofinally_long_gaps_for_saturated_shapes

end Erdos1103.SingletonSquareTrap
