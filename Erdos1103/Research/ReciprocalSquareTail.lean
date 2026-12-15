import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1103.ReciprocalSquareTail

/-!
# Quantitative reciprocal-square tail, with no prime-number theory

The exact finite outside-prime counting estimates in PR #14 reduce
to a sum of floor(n/p²)+1 over primes beyond a wheel cutoff y.
The lemmas below bound the reciprocal-square contribution *without*
discarding the separate +1 term; in particular, primality is not
needed to control the reciprocal-square sum.
-/

/-- Any finite set of naturals strictly above y and at most U has
a reciprocal-square sum at most 2/(y+1). This uses a fully proved
Mathlib p-series lemma, not an assumed numerical density. -/
theorem finite_reciprocal_square_tail
    (R : Finset ℕ) (y U : ℕ)
    (hR : ∀ p ∈ R, y < p ∧ p ≤ U) :
    (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) ≤
      (2 : ℝ) / (y+1) := by
  classical
  have hsubset : R ⊆ Finset.Ioo y (U+1) := by
    intro p hp
    obtain ⟨hpy,hpU⟩ := hR p hp
    exact Finset.mem_Ioo.mpr ⟨hpy,by omega⟩
  calc
    (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹)
        ≤ ∑ p ∈ Finset.Ioo y (U+1), ((p : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (by intro p hp hpout; positivity)
    _ ≤ (2 : ℝ) / (y+1) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
        (sum_Ioo_inv_sq_le (α := ℝ) y (U+1))

/-- The ACTUAL integer floor terms, cast into reals, obey the
same reciprocal-square estimate. No rounding loss is omitted:
the +1 per eligible prime must be handled separately. -/
theorem finite_division_square_tail
    (R : Finset ℕ) (n y U : ℕ)
    (hR : ∀ p ∈ R, y < p ∧ p ≤ U) :
    (∑ p ∈ R, ((n / (p*p) : ℕ) : ℝ)) ≤
      (n : ℝ) * ((2 : ℝ) / (y+1)) := by
  classical
  calc
    (∑ p ∈ R, ((n / (p*p) : ℕ) : ℝ))
      ≤ ∑ p ∈ R, (n : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        calc
          ((n / (p*p) : ℕ) : ℝ)
            ≤ (n : ℝ) / ((p*p : ℕ) : ℝ) := Nat.cast_div_le
          _ = (n : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
            simp only [Nat.cast_mul, pow_two, div_eq_mul_inv]
    _ = (n : ℝ) * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ (n : ℝ) * ((2 : ℝ) / (y+1)) :=
      mul_le_mul_of_nonneg_left
        (finite_reciprocal_square_tail R y U hR)
        (Nat.cast_nonneg _)

/-- A symbolic upper bound retaining the *entire* rounding cost:
one per prime in R. The missing global proof is an independent
bound on |R| plus a concrete choice of window length n. -/
theorem finite_division_square_with_rounding
    (R : Finset ℕ) (k n y U : ℕ)
    (hR : ∀ p ∈ R, y < p ∧ p ≤ U) :
    (∑ p ∈ R, (k+1) * (n/(p*p)+1) : ℕ) ≤
      ((k+1 : ℕ) : ℝ) *
        ((n : ℝ) * ((2 : ℝ) / (y+1)) + R.card) := by
  classical
  have hdiv := finite_division_square_tail R n y U hR
  have hcast :
      ((∑ p ∈ R, (k+1)*(n/(p*p)+1) : ℕ) : ℝ) =
        (k+1 : ℝ) * ((∑ p ∈ R, ((n/(p*p):ℕ) : ℝ)) + R.card) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcast]
  have hle :
      (∑ p ∈ R, ((n/(p*p):ℕ) : ℝ)) + (R.card : ℝ)
        ≤ (n : ℝ) * ((2 : ℝ)/(y+1)) + (R.card : ℝ) := by
    linarith only [hdiv]
  have hmul := mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ (k : ℝ) + 1)
  simpa only [Nat.cast_add, Nat.cast_one] using hmul

#print axioms finite_reciprocal_square_tail
#print axioms finite_division_square_tail
#print axioms finite_division_square_with_rounding

end Erdos1103.ReciprocalSquareTail
