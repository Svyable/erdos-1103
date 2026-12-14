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

#print axioms affine_obstructions_same_residue
#print axioms affine_obstruction_count_le
#print axioms finite_affine_family_obstruction_count_le
#print axioms prime_square_mixed_hits_le

end Erdos1103.PrimeSquareProgression
