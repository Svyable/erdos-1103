import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1103.PrimeSquareProgression

/-!
# Exact affine progression collision count

A one-dimensional prime-square sieve starts with an unconditional
algebraic theorem: if c is coprime to the modulus m, every affine
obstruction m | c*i+a occupies at most ONE residue class of i mod m.

Unlike a density heuristic, the theorem below counts all indices in
an actual interval [0,n), retaining the unavoidable rounding +1.
It applies to all positive moduli, not just prime squares.
-/

/-- Every two indices whose affine forms are divisible by m occupy
the SAME class mod m when the slope is coprime to m. -/
theorem affine_obstructions_same_residue
    (c m a i j : ℕ) (hcop : c.Coprime m)
    (hi : m ∣ c*i+a) (hj : m ∣ c*j+a) :
    i ≡ j [MOD m] := by
  have hsame : c*i+a ≡ c*j+a [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hi).trans
      (Nat.modEq_zero_iff_dvd.mpr hj).symm
  have hmul : c*i ≡ c*j [MOD m] :=
    Nat.ModEq.add_right_cancel' a hsame
  have hmc : Nat.gcd m c = 1 := hcop.symm
  exact Nat.ModEq.cancel_left_of_coprime hmc hmul

/-- All actual hits among n successive indices are bounded by
floor(n/m)+1. This uses Mathlib's exact count of one residue
class modulo m, not a probabilistic approximation. -/
theorem affine_obstruction_count_le
    (c m a n : ℕ) (hm : 0 < m) (hcop : c.Coprime m) :
    ((Finset.range n).filter (fun i => m ∣ c*i+a)).card
      ≤ n/m+1 := by
  classical
  let S : Finset ℕ := (Finset.range n).filter (fun i => m ∣ c*i+a)
  by_cases hS : S.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hS
    have hi₀div : m ∣ c*i₀+a := (Finset.mem_filter.mp hi₀).2
    have hsub :
        S ⊆ (Finset.range n).filter (fun i => i ≡ i₀ [MOD m]) := by
      intro i hi
      obtain ⟨hin,hdiv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨hin, affine_obstructions_same_residue
          c m a i i₀ hcop hdiv hi₀div⟩
    have hcard := Finset.card_le_card hsub
    have hcount :
        ((Finset.range n).filter (fun i => i ≡ i₀ [MOD m])).card =
          n/m + if i₀ % m < n % m then 1 else 0 := by
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_modEq_card (b := n) (r := m) hm i₀
    change S.card ≤ n/m+1
    split_ifs at hcount <;> omega
  · have hzero : S = ∅ := by
      simpa only [Finset.not_nonempty_iff_eq_empty] using hS
    change S.card ≤ n/m+1
    simp [hzero]

/-- Uniform union bound for an actual finite family of affine
shifts. Collisions between the shifts can only improve the count. -/
theorem finite_affine_family_obstruction_count_le
    (A : Finset ℕ) (c m n : ℕ)
    (hm : 0 < m) (hcop : c.Coprime m) :
    ((Finset.range n).filter
      (fun i => ∃ a ∈ A, m ∣ c*i+a)).card
        ≤ A.card*(n/m+1) := by
  classical
  let T : ℕ → Finset ℕ :=
    fun a => (Finset.range n).filter (fun i => m ∣ c*i+a)
  have hsub :
      ((Finset.range n).filter
        (fun i => ∃ a ∈ A, m ∣ c*i+a)) ⊆ A.biUnion T := by
    intro i hi
    obtain ⟨hir, a, ha, hdiv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_filter.mpr ⟨hir,hdiv⟩⟩
  calc
    ((Finset.range n).filter
        (fun i => ∃ a ∈ A, m ∣ c*i+a)).card
        ≤ (A.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (T a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, (n/m+1) := by
          apply Finset.sum_le_sum
          intro a ha
          exact affine_obstruction_count_le c m a n hm hcop
    _ = A.card*(n/m+1) := by simp

/-- A real square-prime modulus outside the wheel gives the
same one-class estimate for a single mixed sum t₀+iQ+a. -/
theorem prime_square_mixed_hits_le
    (p Q t₀ a n : ℕ) (hp : p.Prime)
    (hnot : ¬p ∣ Q) :
    ((Finset.range n).filter
      (fun i => p*p ∣ t₀+i*Q+a)).card ≤ n/(p*p)+1 := by
  have hcopP : Q.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hnot)
  have hcop : Q.Coprime (p*p) := by
    simpa [pow_two] using hcopP.pow_right 2
  have h := affine_obstruction_count_le Q (p*p) (t₀+a) n
    (mul_pos hp.pos hp.pos) hcop
  simpa only [Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using h


/-! ## All shifts at a genuinely outside prime

The outside-prime condition is established from the actual finite
prime-square wheel, not assumed as a synthetic coprimality label.
For p outside a wheel containing 2, the diagonal 2t contributes
ONE additional affine family, with the same floor+1 budget.
-/

/-- A prime missing from a finite set of primes cannot divide
their prime-square wheel. This converts the source `p ∉ P`
hypothesis into the coprimality needed by the progression sieve. -/
theorem outside_prime_not_dvd_wheel
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (p : ℕ) (hp : p.Prime) (hpout : p ∉ P) :
    ¬ p ∣ (∏ q ∈ P, q ^ 2) := by
  intro hdiv
  obtain ⟨q,hq,hpq2⟩ :=
    (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q ^ 2)).mp hdiv
  have hdiv2 : p ∣ q*q := by simpa only [pow_two] using hpq2
  have hpq : p ∣ q := by
    rcases (hp.dvd_mul).mp hdiv2 with h | h
    · exact h
    · exact h
  have heq : p=q :=
    (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hpq
  apply hpout
  simpa only [heq] using hq

/-- The NEW diagonal 2(t₀+iQ) has the same one-class prime-square
budget for every odd prime p not dividing Q. The exceptional
prime 2 is handled inside the wheel, not via this lemma. -/
theorem prime_square_diagonal_hits_le
    (p Q t₀ n : ℕ) (hp : p.Prime)
    (hpodd : p ≠ 2) (hnot : ¬p ∣ Q) :
    ((Finset.range n).filter
      (fun i => p*p ∣ (t₀+i*Q)+(t₀+i*Q))).card
        ≤ n/(p*p)+1 := by
  have htwo : (2:ℕ).Coprime p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hpodd)
  have hcopTwo : (2:ℕ).Coprime (p*p) := by
    simpa only [pow_two] using htwo.pow_right 2
  have hQp : Q.Coprime p :=
    Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hnot)
  have hcopQ : Q.Coprime (p*p) := by
    simpa only [pow_two] using hQp.pow_right 2
  have hcop : (2*Q).Coprime (p*p) := hcopTwo.mul_left hcopQ
  have hform : ∀ i : ℕ,
      (t₀+i*Q)+(t₀+i*Q) = (2*Q)*i+2*t₀ := by
    intro i
    ring
  simpa only [hform] using
    (affine_obstruction_count_le (2*Q) (p*p) (2*t₀) n
      (mul_pos hp.pos hp.pos) hcop)

/-- Uniform one-prime bound for ALL new self- and mixed-sum
obstructions of the actual seed. The factor |F|+1 accounts for
the diagonal and the |F| old mixed shifts, without assuming
disjointness of their forbidden residue classes. -/
theorem outside_prime_all_sum_hits_le
    (F P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hTwo : (2:ℕ) ∈ P)
    (p : ℕ) (hp : p.Prime) (hpout : p ∉ P)
    (Q t₀ n : ℕ) (hQ : Q = ∏ q ∈ P, q ^ 2) :
    ((Finset.range n).filter (fun i =>
      p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
      ∃ a ∈ F, p*p ∣ t₀+i*Q+a)).card
        ≤ (F.card+1)*(n/(p*p)+1) := by
  classical
  have hpodd : p ≠ 2 := by
    intro heq
    exact hpout (heq ▸ hTwo)
  have hpnot : ¬p ∣ Q := by
    rw [hQ]
    exact outside_prime_not_dvd_wheel P hP p hp hpout
  let D : Finset ℕ := (Finset.range n).filter
    (fun i => p*p ∣ (t₀+i*Q)+(t₀+i*Q))
  let T : ℕ → Finset ℕ := fun a => (Finset.range n).filter
    (fun i => p*p ∣ t₀+i*Q+a)
  let M : Finset ℕ := (Finset.range n).filter
    (fun i => ∃ a ∈ F, p*p ∣ t₀+i*Q+a)
  have hdiag : D.card ≤ n/(p*p)+1 :=
    prime_square_diagonal_hits_le p Q t₀ n hp hpodd hpnot
  have hmixSub : M ⊆ F.biUnion T := by
    intro i hi
    obtain ⟨hir,a,ha,hdiv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_filter.mpr ⟨hir,hdiv⟩⟩
  have hmix : M.card ≤ F.card*(n/(p*p)+1) := by
    calc
      M.card ≤ (F.biUnion T).card := Finset.card_le_card hmixSub
      _ ≤ ∑ a ∈ F, (T a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ F, (n/(p*p)+1) := by
            apply Finset.sum_le_sum
            intro a ha
            exact prime_square_mixed_hits_le p Q t₀ a n hp hpnot
      _ = F.card*(n/(p*p)+1) := by simp
  have hunion :
      ((Finset.range n).filter (fun i =>
        p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
        ∃ a ∈ F, p*p ∣ t₀+i*Q+a)) = D ∪ M := by
    ext i
    simp only [D, M, Finset.mem_filter, Finset.mem_union]
    tauto
  calc
    ((Finset.range n).filter (fun i =>
      p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
      ∃ a ∈ F, p*p ∣ t₀+i*Q+a)).card
      = (D ∪ M).card := congrArg Finset.card hunion
    _ ≤ D.card+M.card := Finset.card_union_le _ _
    _ ≤ (n/(p*p)+1)+F.card*(n/(p*p)+1) :=
      Nat.add_le_add hdiag hmix
    _ = (F.card+1)*(n/(p*p)+1) := by ring


/-! ## Global (finite) aggregation of actual outside prime-square obstructions

The union-bound loss is now an **actual finite sum over outside
primes**, not a per-prime hypothesis. The next step is to choose a
cutoff U and prove no prime with p²>U can obstruct positive sums.
-/

/-- The actual finite set of index failures at a particular prime. -/
noncomputable def badAtPrime
    (F : Finset ℕ) (p Q t₀ n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i =>
    p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
    ∃ a ∈ F, p*p ∣ t₀+i*Q+a)

/-- The actual indices failing at at least one prime of a finite
outside family R. Neither independence nor disjointness is assumed. -/
noncomputable def badAtFinitePrimes
    (F R : Finset ℕ) (Q t₀ n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i =>
    ∃ p ∈ R, p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
      ∃ a ∈ F, p*p ∣ t₀+i*Q+a)

/-- Exact global finite prime-square sieve aggregation:
all collisions among distinct primes and different shifts can
only REDUCE the union size. The local count is the fully certified
source-level diagonal-plus-mixed estimate, without an extra premise. -/
theorem finite_outside_prime_family_hits_le
    (F P R : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hTwo : (2:ℕ) ∈ P)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∉ P)
    (Q t₀ n : ℕ) (hQ : Q = ∏ q ∈ P, q ^ 2) :
    (badAtFinitePrimes F R Q t₀ n).card ≤
      ∑ p ∈ R, (F.card+1)*(n/(p*p)+1) := by
  classical
  let T : ℕ → Finset ℕ := fun p => badAtPrime F p Q t₀ n
  have hsub :
      badAtFinitePrimes F R Q t₀ n ⊆ R.biUnion T := by
    intro i hi
    obtain ⟨hir,p,hpR,hdiv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr
      ⟨p,hpR,Finset.mem_filter.mpr ⟨hir,hdiv⟩⟩
  calc
    (badAtFinitePrimes F R Q t₀ n).card ≤ (R.biUnion T).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ p ∈ R, (T p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ R, (F.card+1)*(n/(p*p)+1) := by
      apply Finset.sum_le_sum
      intro p hpR
      obtain ⟨hp,hpout⟩ := hR p hpR
      exact outside_prime_all_sum_hits_le F P hP hTwo
        p hp hpout Q t₀ n hQ

/-- An explicit finite outside-prime range from an endpoint U,
including only primes not in the CRT wheel. -/
noncomputable def outsidePrimesUpTo
    (P : Finset ℕ) (U : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 (Nat.sqrt U)).filter
    (fun p => p.Prime ∧ p ∉ P)

/-- Membership of the explicit cutoff set means the prime is genuine
and absent from the source wheel. -/
theorem outsidePrimesUpTo_prime
    (P : Finset ℕ) (U p : ℕ)
    (hp : p ∈ outsidePrimesUpTo P U) :
    p.Prime ∧ p ∉ P := by
  classical
  exact (Finset.mem_filter.mp hp).2

/-- All obstruction primes are below sqrt(U), provided each actual
candidate is positive and all its potentially nonsquarefree sums
are at most U. This is the non-asymptotic finite-tail cutoff. -/
theorem outside_square_obstruction_has_cutoff
    (F P : Finset ℕ) (M U Q t₀ n : ℕ)
    (hM : ∀ a ∈ F, a ≤ M)
    (ht₀ : 0 < t₀)
    (hU : 2*(t₀+n*Q)+M ≤ U)
    (i : ℕ) (hi : i < n)
    (p : ℕ) (hp : p.Prime) (hpout : p ∉ P)
    (hbad : p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
      ∃ a ∈ F, p*p ∣ t₀+i*Q+a) :
    p ∈ outsidePrimesUpTo P U := by
  classical
  have hti : 0 < t₀+i*Q := by omega
  have hle : t₀+i*Q ≤ t₀+n*Q := by
    have hmul : i*Q ≤ n*Q :=
      Nat.mul_le_mul_right Q (Nat.le_of_lt hi)
    omega
  have hpos : 0 < (t₀+i*Q)+(t₀+i*Q) := by omega
  have hbound : (t₀+i*Q)+(t₀+i*Q) ≤ U := by omega
  have hpSq : p*p ≤ U := by
    rcases hbad with hdiag | ⟨a,ha,hmixed⟩
    · exact (Nat.le_of_dvd hpos hdiag).trans hbound
    · have hposMix : 0 < t₀+i*Q+a := by omega
      have hMbound := hM a ha
      have hMixU : t₀+i*Q+a ≤ U := by omega
      exact (Nat.le_of_dvd hposMix hmixed).trans hMixU
  have hpSqrt : p ≤ Nat.sqrt U := by
    rw [Nat.le_sqrt]
    simpa only [pow_two] using hpSq
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_Icc.mpr ⟨hp.two_le,hpSqrt⟩
  · exact ⟨hp,hpout⟩

/-- A finite index set defined by an existential over all primes.
    It must be declared noncomputable so theorem signatures do not
    demand an algorithm deciding arbitrary prime existence. -/
noncomputable def outsideAllPrimeBadIndices
    (F P : Finset ℕ) (Q t₀ n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i =>
    ∃ p : ℕ, p.Prime ∧ p ∉ P ∧
      (p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
       ∃ a ∈ F, p*p ∣ t₀+i*Q+a))

/-- With an explicit positive endpoint bound, the ACTUAL all-prime
outside-tail failure set is contained in a finite union over
p ≤ sqrt(U); no infinite-prime union is hidden in the theorem. -/
theorem outside_tail_reduces_to_finite_cutoff
    (F P : Finset ℕ) (M U Q t₀ n : ℕ)
    (hM : ∀ a ∈ F, a ≤ M)
    (ht₀ : 0 < t₀)
    (hU : 2*(t₀+n*Q)+M ≤ U) :
    outsideAllPrimeBadIndices F P Q t₀ n ⊆
    badAtFinitePrimes F (outsidePrimesUpTo P U) Q t₀ n := by
  classical
  intro i hi
  change i ∈ (Finset.range n).filter (fun i =>
    ∃ p : ℕ, p.Prime ∧ p ∉ P ∧
      (p*p ∣ (t₀+i*Q)+(t₀+i*Q) ∨
       ∃ a ∈ F, p*p ∣ t₀+i*Q+a)) at hi
  obtain ⟨hir,p,hp,hpout,hbad⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨hir,p,?_,hbad⟩
  exact outside_square_obstruction_has_cutoff
    F P M U Q t₀ n hM ht₀ hU i
    (Finset.mem_range.mp hir) p hp hpout hbad

/-- The actual global tail is bounded by a finite, explicit
prime-square sum with no analytic assumptions. The *sole* remaining
numerical wall is making that sum < n uniformly in the endpoint. -/
theorem outside_square_tail_global_finite_bound
    (F P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hTwo : (2:ℕ) ∈ P)
    (M U Q t₀ n : ℕ)
    (hM : ∀ a ∈ F, a ≤ M)
    (ht₀ : 0 < t₀)
    (hQ : Q = ∏ q ∈ P, q ^ 2)
    (hU : 2*(t₀+n*Q)+M ≤ U) :
    (outsideAllPrimeBadIndices F P Q t₀ n).card ≤
      ∑ p ∈ outsidePrimesUpTo P U,
        (F.card+1)*(n/(p*p)+1) := by
  have hsub := outside_tail_reduces_to_finite_cutoff
    F P M U Q t₀ n hM ht₀ hU
  have hc := Finset.card_le_card hsub
  exact hc.trans (finite_outside_prime_family_hits_le
    F P (outsidePrimesUpTo P U) hP hTwo
    (fun p hp => outsidePrimesUpTo_prime P U p hp) Q t₀ n hQ)

#print axioms finite_outside_prime_family_hits_le
#print axioms outsidePrimesUpTo_prime
#print axioms outside_square_obstruction_has_cutoff
#print axioms outside_tail_reduces_to_finite_cutoff
#print axioms outside_square_tail_global_finite_bound

#print axioms outside_prime_not_dvd_wheel
#print axioms prime_square_diagonal_hits_le
#print axioms outside_prime_all_sum_hits_le

#print axioms affine_obstructions_same_residue
#print axioms affine_obstruction_count_le
#print axioms finite_affine_family_obstruction_count_le
#print axioms prime_square_mixed_hits_le

end Erdos1103.PrimeSquareProgression
