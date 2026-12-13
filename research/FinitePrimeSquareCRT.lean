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

#print axioms pairwise_prime_square_coprime
#print axioms finite_prime_square_crt

end Erdos1103.FinitePrimeSquareCRT
