import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Erdos1103.AutomaticAdmissibility

/-! # Automatic admissibility of squarefree-sum seeds

The predicates below are copied verbatim from the original `Challenge.lean`.
That file has unrelated `sorry` scaffolding and is deliberately not imported.

The real invariant is stronger than the historical assumption of admissibility:
the diagonal sums alone force the zero residue class to be absent modulo
EVERY prime square. Legal pair sums also forbid opposite residues.
-/

/-- All old pair sums, *including diagonal sums*, are squarefree. -/
def SquarefreeSums (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Squarefree (a + b)

/-- The exact original repository definition of admissibility. -/
def Admissible (F : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ZMod (p ^ 2),
    ∀ a ∈ F, (a : ZMod (p ^ 2)) ≠ b

/-- The exact original repository definition of a legal extension. -/
def LegalExtension (F : Finset ℕ) (t : ℕ) : Prop :=
  t ∉ F ∧ SquarefreeSums (insert t F)

/-- Diagonal squarefreeness implies squarefreeness of every member. -/
theorem member_squarefree (F : Finset ℕ)
    (hdiag : ∀ a ∈ F, Squarefree (a + a))
    {a : ℕ} (ha : a ∈ F) : Squarefree a := by
  intro d hd
  exact (hdiag a ha) d (dvd_add hd hd)

/-- For any prime square, the ZERO class is absent from a set whose
    diagonal sums are squarefree. No positivity or cardinality
    assumption is needed. -/
theorem diagonal_prime_square_nonzero (F : Finset ℕ)
    (hdiag : ∀ a ∈ F, Squarefree (a + a))
    {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ∈ F) :
    (a : ZMod (p ^ 2)) ≠ 0 := by
  intro hz
  have hpdiv : p ^ 2 ∣ a :=
    (ZMod.natCast_eq_zero_iff a (p ^ 2)).mp hz
  have hpdiv2 : p ^ 2 ∣ a + a := dvd_add hpdiv hpdiv
  have hpdivsq : p * p ∣ a + a := by
    simpa only [pow_two] using hpdiv2
  exact (Nat.squarefree_iff_prime_squarefree.mp (hdiag a ha) p hp) hpdivsq

/-- Key lemma: diagonals alone provide ONE COMMON unused residue
    class at EVERY prime square, namely zero. The witness is explicit. -/
theorem diagonal_implies_admissible (F : Finset ℕ)
    (hdiag : ∀ a ∈ F, Squarefree (a + a)) :
    Admissible F := by
  intro p hp
  refine ⟨0, ?_⟩
  intro a ha
  exact diagonal_prime_square_nonzero F hdiag hp ha

/-- Main bridge, unconditional and exact for the source predicates:
    every squarefree-sum prefix is automatically admissible. -/
theorem legal_implies_admissible (F : Finset ℕ)
    (hF : SquarefreeSums F) : Admissible F := by
  apply diagonal_implies_admissible F
  intro a ha
  exact hF a ha a ha

/-- Stronger local geometry: no two occupied residues are opposite
    modulo a prime square, including the self-pair case. -/
theorem legal_no_opposite (F : Finset ℕ)
    (hF : SquarefreeSums F) {p : ℕ} (hp : p.Prime)
    {a b : ℕ} (ha : a ∈ F) (hb : b ∈ F) :
    (a : ZMod (p ^ 2)) ≠ -(b : ZMod (p ^ 2)) := by
  intro heq
  have hz : ((a + b : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_add, heq]
    simp
  have hpdiv : p ^ 2 ∣ a + b :=
    (ZMod.natCast_eq_zero_iff (a + b) (p ^ 2)).mp hz
  have hpdivsq : p * p ∣ a + b := by
    simpa only [pow_two] using hpdiv
  exact (Nat.squarefree_iff_prime_squarefree.mp (hF a ha b hb) p hp) hpdivsq

/-- Every actual extension remains admissible without any
    preservation hypothesis or a separate CRT argument. -/
theorem extension_implies_admissible (F : Finset ℕ) (t : ℕ)
    (hext : LegalExtension F t) :
    Admissible (insert t F) :=
  legal_implies_admissible (insert t F) hext.2

#print axioms member_squarefree
#print axioms diagonal_prime_square_nonzero
#print axioms diagonal_implies_admissible
#print axioms legal_implies_admissible
#print axioms legal_no_opposite
#print axioms extension_implies_admissible

end Erdos1103.AutomaticAdmissibility
