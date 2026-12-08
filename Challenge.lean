/-
  Erdős 1103 — gap to the next legal term (SCAFFOLD, not a repo).

  Problem (erdosproblems.com/1103): A = {a_1 < a_2 < ...} with every n ∈ A + A
  squarefree. How fast must A grow? No formal-conjectures statement exists
  (1103.lean absent); this file writes the statement from scratch.

  Target: the Finite Extension Lemma — for a finite admissible F with |F| = k,
  a legal next term appears within exp(C√k) above max F.
  See README.md for the plan and the verdict (written: tractable; Lean: not yet).
-/
module

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

namespace Erdos1103

/-- A finite set has squarefree sums if every pairwise sum (including a + a)
    is squarefree. -/
def SquarefreeSums (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Squarefree (a + b)

/-- Admissibility (van Doorn–Tao): F avoids at least one residue class
    mod p² for every prime p. This is exactly the extendability condition:
    if F is admissible, the forbidden residues {-a mod p²} miss a class at
    every p, so a legal next term exists prime by prime. -/
def Admissible (F : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ZMod (p ^ 2), ∀ a ∈ F, (a : ZMod (p ^ 2)) ≠ b

/-- t is a legal next term for F: it extends F to a legal set. -/
def LegalExtension (F : Finset ℕ) (t : ℕ) : Prop :=
  t ∉ F ∧ SquarefreeSums (insert t F)

/-- TARGET THEOREM (Finite Extension Lemma).
    There is an absolute constant C such that every finite admissible F with
    |F| = k has a legal next term within exp(C√k) above max F.
    Summing the gaps gives a_j ≲ exp(C'√j), beating van Doorn–Tao's
    exp(5j/log j) and reproving the (unverified) Hu claimed bound. -/
theorem finite_extension_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℕ, F.Admissible → F.Nonempty →
      ∃ t : ℕ, LegalExtension F t ∧
        t ≤ F.max' ‹F.Nonempty› +
          Nat.ceil (Real.exp (C * Real.sqrt F.card)) := by
  sorry -- TODO: needs the uniform quadratic Brun sieve (Lemma 2); see README.md

/-- LEMMA 1 (CRT step — the formalizable piece).
    For y a cutoff and M = ∏_{p ≤ y} p², admissibility yields a residue class
    r mod M such that every t ≡ r (mod M) dodges p² | t + a for all p ≤ y
    and all a ∈ F. Provable from ZMod.chineseRemainder + Admissible. -/
theorem crt_step (F : Finset ℕ) (hF : F.Admissible) (y : ℕ) :
    ∃ M : ℕ, ∃ r : ZMod M,
      (∀ p : ℕ, p.Prime → p ≤ y → ∀ a ∈ F, ∀ t : ℕ,
        (t : ZMod M) = r → ¬ (p ^ 2 : ℕ) ∣ (t + a)) := by
  sorry -- TODO: CRT over the finitely many primes ≤ y; M = ∏ p^2

end Erdos1103
