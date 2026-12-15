import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Erdos1103.FinitePrimeSquareCRT

open scoped Function

/-!
# Finite prime-square CRT with an explicit endpoint-height cost

For any FINITE set of primes and any chosen residue mod p² at each prime,
a single natural candidate above an arbitrary threshold realizes all
choices simultaneously. This is independent of the analytic sieve for
the infinitely many primes NOT in the chosen finite wheel.

No claim of a cardinality-only window is made: the actual wheel modulus
is retained in the height estimate.
-/

/-- Distinct primes have coprime squares, precisely the finite
    pairwise-coprimality hypothesis needed for the Mathlib CRT. -/
theorem pairwise_prime_square_coprime
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.Pairwise (P : Set ℕ)
      (Nat.Coprime on (fun p : ℕ => p ^ 2)) := by
  intro p hp q hq hpq
  have hprimeP : p.Prime := hP p (by simpa using hp)
  have hprimeQ : q.Prime := hP q (by simpa using hq)
  have hcop : p.Coprime q :=
    (Nat.coprime_primes hprimeP hprimeQ).mpr hpq
  exact (hcop.pow_left 2).pow_right 2

/-- A *genuine* integer realizes any prescribed finite family of
    prime-square classes and lies above B. Its cost retains the full
    CRT wheel Q = ∏_{p∈P} p² rather than claiming a uniform gap in |P|.

    The residue selector r is dependent on p, so it cannot silently
    substitute independent integer representatives with wrong moduli. -/
theorem finite_prime_square_crt
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : (p : ℕ) → ZMod (p ^ 2)) (B : ℕ) :
    ∃ t : ℕ, B < t ∧
      t ≤ (∏ p ∈ P, p ^ 2) * (B + 2) ∧
      ∀ p ∈ P, (t : ZMod (p ^ 2)) = r p := by
  classical
  let s : ℕ → ℕ := fun p => p ^ 2
  let a : ℕ → ℕ := fun p => (r p).val
  have hnonzero : ∀ p ∈ P, s p ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (hP p hp).ne_zero
  have hpair : Set.Pairwise (P : Set ℕ)
      (Nat.Coprime on s) := by
    simpa only [s] using pairwise_prime_square_coprime P hP
  let c := Nat.chineseRemainderOfFinset a s P hnonzero hpair
  let Q : ℕ := ∏ p ∈ P, s p
  have hQpos : 0 < Q := by
    dsimp [Q, s]
    exact Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos 2)
  have hclt : (c : ℕ) < Q := by
    simpa only [c, Q] using
      (Nat.chineseRemainderOfFinset_lt_prod a s hnonzero hpair)
  let t : ℕ := (c : ℕ) + Q * (B + 1)
  have hQone : 1 ≤ Q := hQpos
  have hmul : B + 1 ≤ Q * (B + 1) := by
    calc
      B + 1 = 1 * (B + 1) := by simp
      _ ≤ Q * (B + 1) := Nat.mul_le_mul_right _ hQone
  have htB : B < t := by
    dsimp [t]
    omega
  have htBound : t ≤ Q * (B + 2) := by
    dsimp [t]
    calc
      (c : ℕ) + Q * (B + 1) ≤ Q + Q * (B + 1) :=
        Nat.add_le_add_right (Nat.le_of_lt hclt) _
      _ = Q * (B + 2) := by ring
  have htQ : t ≡ (c : ℕ) [MOD Q] := by
    have hh : Q * (B + 1) + (c : ℕ) ≡ (c : ℕ) [MOD Q] :=
      Nat.ModEq.modulus_mul_add
    simpa only [t, Nat.add_comm] using hh
  refine ⟨t, htB, ?_, ?_⟩
  · simpa only [Q, s] using htBound
  · intro p hp
    have hpdiv : s p ∣ Q := by
      dsimp [Q]
      exact Finset.dvd_prod_of_mem s hp
    have hc : (c : ℕ) ≡ a p [MOD s p] := c.property p hp
    have hmod : t ≡ a p [MOD s p] :=
      (htQ.of_dvd hpdiv).trans hc
    have hcast :
        (t : ZMod (p ^ 2)) =
        ((r p).val : ZMod (p ^ 2)) := by
      apply (ZMod.natCast_eq_natCast_iff t (r p).val (p ^ 2)).mpr
      exact hmod
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (hP p hp).ne_zero⟩
    exact hcast.trans (ZMod.natCast_zmod_val (r p))


/-- A genuinely endpoint-independent **finite-wheel** gap, stronger
than the coarse Q*(B+2) bound: every interval of Q consecutive
integers contains one representative of every prescribed compatible
prime-square CRT class. Q retains the full wheel product, so this
does NOT contradict the global all-prime CRT/Dirichlet obstruction. -/
theorem finite_prime_square_crt_every_wheel_window
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : (p : ℕ) → ZMod (p ^ 2)) (B : ℕ) :
    ∃ t : ℕ, B < t ∧
      t ≤ B + (∏ p ∈ P, p ^ 2) ∧
      ∀ p ∈ P, (t : ZMod (p ^ 2)) = r p := by
  classical
  obtain ⟨t,htB,_,htP⟩ := finite_prime_square_crt P hP r B
  let Q : ℕ := ∏ p ∈ P, p ^ 2
  have hQpos : 0<Q := by
    dsimp [Q]
    exact Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos 2)
  let d : ℕ := t-(B+1)
  have hdEq : t=B+1+d := by dsimp [d]; omega
  let t' : ℕ := B+1+d%Q
  have hnear : B<t' ∧ t'≤B+Q := by
    have hdlt : d%Q<Q := Nat.mod_lt d hQpos
    dsimp [t']
    omega
  have hmodQ : t' ≡ t [MOD Q] := by
    have hh : d%Q ≡ d [MOD Q] := Nat.mod_modEq d Q
    have hsum : B+1+d%Q ≡ B+1+d [MOD Q] :=
      hh.add_left (B+1)
    simpa only [t', hdEq] using hsum
  refine ⟨t',hnear.1,?_,?_⟩
  · simpa only [Q] using hnear.2
  · intro p hp
    have hpdiv : p ^ 2 ∣ Q := by
      dsimp [Q]
      exact Finset.dvd_prod_of_mem (fun p => p ^ 2) hp
    have hmodP : t' ≡ t [MOD p ^ 2] := hmodQ.of_dvd hpdiv
    have heq : (t' : ZMod (p ^ 2)) = (t : ZMod (p ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff t' t (p ^ 2)).mpr hmodP
    exact heq.trans (htP p hp)


/-! ## Quantitative finite-wheel supply and the exact squarefree tail

The wheel gives not merely one candidate, but one candidate in every
consecutive Q-block and a full Q-spaced progression of n candidates.
A strict upper bound on the number failing the outside-prime-square
tests then yields an ACTUAL legal extension. The missing analytic
estimate is an explicit, inspectable assumption, never an axiom.
-/

/-- Source-level diagonal-inclusive squarefree-sum legality. -/
def SquarefreeSums (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Squarefree (a + b)

/-- Exact source-level extension criterion, including repeated sums. -/
def LegalExtension (F : Finset ℕ) (t : ℕ) : Prop :=
  t ∉ F ∧ SquarefreeSums (insert t F)

/-- A genuine outside-wheel obstruction of an actual candidate t. -/
def OutsideSquareBad (F P : Finset ℕ) (t : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∉ P ∧
    (p*p ∣ t+t ∨ ∃ a ∈ F, p*p ∣ t+a)

/-- Number of the n actual wheel-progression candidates obstructed by
at least one prime square outside P. The predicate is mathematically
finite to COUNT but is not computationally decidable by Lean without
classical choice: its existential quantifier ranges over all primes. -/
noncomputable def outsideSquareBadCount
    (F P : Finset ℕ) (t₀ Q n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun i =>
    OutsideSquareBad F P (t₀+i*Q))).card

/-- A Q-spaced integer progression contains EXACTLY n distinct
candidates, with no density heuristics or asymptotic assumption. -/
theorem wheel_progression_card (Q t₀ n : ℕ) (hQ : 0 < Q) :
    ((Finset.range n).image (fun i => t₀+i*Q)).card = n := by
  classical
  have hinj : Function.Injective (fun i : ℕ => t₀+i*Q) := by
    intro i j hij
    have hmul : i*Q=j*Q := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hQ hmul
  simpa using Finset.card_image_of_injective (Finset.range n) hinj

/-- Strong finite-CRT supply: for EVERY B and n, a single base
representative t₀ generates n actual congruent integers, all in
(B,B+nQ], one in each consecutive Q-block. -/
theorem wheel_progression_supply
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : (p : ℕ) → ZMod (p ^ 2)) (B n : ℕ) :
    ∃ t₀ : ℕ,
      B < t₀ ∧ t₀ ≤ B + (∏ p ∈ P, p ^ 2) ∧
      (∀ p ∈ P, (t₀ : ZMod (p ^ 2)) = r p) ∧
      (∀ i < n,
         B < t₀ + i*(∏ p ∈ P, p ^ 2) ∧
         t₀ + i*(∏ p ∈ P, p ^ 2) ≤
           B + n*(∏ p ∈ P, p ^ 2) ∧
         ∀ p ∈ P,
           ((t₀+i*(∏ p ∈ P, p ^ 2) : ℕ) : ZMod (p ^ 2)) = r p) := by
  classical
  obtain ⟨t₀,hB,hbound,hr⟩ :=
    finite_prime_square_crt_every_wheel_window P hP r B
  let Q : ℕ := ∏ p ∈ P, p ^ 2
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos 2)
  have hb : t₀ ≤ B + Q := hbound
  refine ⟨t₀,hB,hbound,hr,?_⟩
  intro i hi
  have hiN : i + 1 ≤ n := by omega
  have hlow : B < t₀ + i*Q := by omega
  have hupper : t₀ + i*Q ≤ B + n*Q := by
    calc
      t₀ + i*Q ≤ (B+Q)+i*Q := Nat.add_le_add_right hb _
      _ = B + (i+1)*Q := by ring
      _ ≤ B+n*Q := Nat.add_le_add_left
        (Nat.mul_le_mul_right Q hiN) B
  have hmodQ : t₀+i*Q ≡ t₀ [MOD Q] := by
    have hm : Q*i+t₀ ≡ t₀ [MOD Q] :=
      Nat.ModEq.modulus_mul_add
    simpa only [Nat.mul_comm, Nat.add_comm] using hm
  refine ⟨?_,?_,?_⟩
  · simpa only [Q] using hlow
  · simpa only [Q] using hupper
  · intro p hp
    have hdiv : p ^ 2 ∣ Q := by
      dsimp [Q]
      exact Finset.dvd_prod_of_mem (fun p => p ^ 2) hp
    have hz :
        ((t₀+i*Q : ℕ) : ZMod (p ^ 2)) =
          (t₀ : ZMod (p ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (hmodQ.of_dvd hdiv)
    have hrp := hr p hp
    have hresult := hz.trans hrp
    simpa only [Q] using hresult

/-- EXACT transfer into genuine squarefree-sum legality.

For each permitted wheel residue, the number of *actual* candidates
in an n-block progression with some outside-wheel prime-square
obstruction is assumed strictly less than n. This is the only
remaining analytic budget. The conclusion uses one SAME integer t,
preserves all original pair sums, and includes t+t. -/
theorem legal_extension_of_outside_square_budget
    (F : Finset ℕ) (hF : SquarefreeSums F)
    (hne : F.Nonempty)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : (p : ℕ) → ZMod (p ^ 2))
    (B n : ℕ) (hB : F.max' hne ≤ B)
    (hlocal : ∀ p ∈ P,
      (r p + r p ≠ 0) ∧
      (∀ a ∈ F, r p + (a : ZMod (p ^ 2)) ≠ 0))
    (hbudget : ∀ t₀ : ℕ,
      B < t₀ →
      t₀ ≤ B + (∏ p ∈ P, p ^ 2) →
      (∀ p ∈ P, (t₀ : ZMod (p ^ 2)) = r p) →
      outsideSquareBadCount F P t₀
        (∏ p ∈ P, p ^ 2) n < n) :
    ∃ t : ℕ, B < t ∧
      t ≤ B+n*(∏ p ∈ P, p ^ 2) ∧
      LegalExtension F t := by
  classical
  obtain ⟨t₀,ht₀,hbound,hr,hprogress⟩ :=
    wheel_progression_supply P hP r B n
  let Q : ℕ := ∏ p ∈ P, p ^ 2
  have hlt := hbudget t₀ ht₀ hbound hr
  have hcard :
      ((Finset.range n).filter (fun i =>
        OutsideSquareBad F P (t₀+i*Q))).card <
        (Finset.range n).card := by
    simpa only [outsideSquareBadCount, Q, Finset.card_range] using hlt
  obtain ⟨i,hi,hinot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcard
  let t : ℕ := t₀+i*Q
  have hgood : ¬ OutsideSquareBad F P t := by
    intro hbad
    apply hinot
    exact Finset.mem_filter.mpr ⟨hi,hbad⟩
  obtain ⟨htlo, hthi, hres⟩ :=
    hprogress i (Finset.mem_range.mp hi)
  have hlow : B < t := by simpa only [t,Q] using htlo
  have hupp : t ≤ B+n*Q := by simpa only [t,Q] using hthi
  have htailSelf : Squarefree (t+t) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hdiv
    by_cases hpP : p ∈ P
    · have hz : ((t+t : ℕ) : ZMod (p ^ 2)) = 0 := by
        apply (ZMod.natCast_eq_zero_iff (t+t) (p ^ 2)).mpr
        simpa only [pow_two] using hdiv
      have hrp : (t : ZMod (p ^ 2)) = r p := by
        simpa only [t,Q] using hres p hpP
      have heq : r p + r p = 0 := by
        simpa only [Nat.cast_add, hrp] using hz
      exact (hlocal p hpP).1 heq
    · apply hgood
      exact ⟨p,hp,hpP,Or.inl hdiv⟩
  have htailMix : ∀ a ∈ F, Squarefree (t+a) := by
    intro a ha
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hdiv
    by_cases hpP : p ∈ P
    · have hz : ((t+a : ℕ) : ZMod (p ^ 2)) = 0 := by
        apply (ZMod.natCast_eq_zero_iff (t+a) (p ^ 2)).mpr
        simpa only [pow_two] using hdiv
      have hrp : (t : ZMod (p ^ 2)) = r p := by
        simpa only [t,Q] using hres p hpP
      have heq : r p + (a : ZMod (p ^ 2)) = 0 := by
        simpa only [Nat.cast_add, hrp] using hz
      exact (hlocal p hpP).2 a ha heq
    · apply hgood
      exact ⟨p,hp,hpP,Or.inr ⟨a,ha,hdiv⟩⟩
  have hnot : t ∉ F := by
    intro htF
    have htle := Finset.le_max' F t htF
    omega
  refine ⟨t,hlow,?_,hnot,?_⟩
  · simpa only [Q] using hupp
  · intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rw [ha,hb]; exact htailSelf
      · rw [ha]; exact htailMix b hb
    · rcases hb with hb | hb
      · rw [hb]
        simpa only [Nat.add_comm] using htailMix a ha
      · exact hF a ha b hb

#print axioms wheel_progression_card
#print axioms wheel_progression_supply
#print axioms legal_extension_of_outside_square_budget

#print axioms finite_prime_square_crt_every_wheel_window

#print axioms pairwise_prime_square_coprime
#print axioms finite_prime_square_crt

end Erdos1103.FinitePrimeSquareCRT
