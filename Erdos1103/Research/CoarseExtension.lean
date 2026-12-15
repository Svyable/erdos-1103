import Erdos1103.Research.FinitePrimeSquareCRT
import Erdos1103.Research.PrimeSquareProgression
import Erdos1103.Research.ReciprocalSquareTail
import Erdos1103.Research.ExplicitEndpointBudget
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1103.CoarseExtension


/-- Every old member of a legal prefix specifies a locally admissible
    extension residue modulo EVERY prime square, including the diagonal
    test. This uses squarefree old mixed sums, never arbitrary
    independent local choices. -/
theorem member_gives_locally_legal_residue
    (F : Finset ℕ) (hF : Erdos1103.FinitePrimeSquareCRT.SquarefreeSums F)
    {a₀ : ℕ} (ha₀ : a₀ ∈ F) {p : ℕ} (hp : p.Prime) :
    ((a₀ : ZMod (p ^ 2)) + (a₀ : ZMod (p ^ 2)) ≠ 0) ∧
      (∀ a ∈ F,
        (a₀ : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) ≠ 0) := by
  have hsafe (a : ℕ) (ha : a ∈ F) :
      (a₀ : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) ≠ 0 := by
    intro hzero
    have hzNat : ((a₀ + a : ℕ) : ZMod (p ^ 2)) = 0 := by
      simpa only [Nat.cast_add] using hzero
    have hdiv : p ^ 2 ∣ a₀ + a :=
      (ZMod.natCast_eq_zero_iff (a₀ + a) (p ^ 2)).mp hzNat
    have hdivsq : p * p ∣ a₀ + a := by
      simpa only [pow_two] using hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp
      (hF a₀ ha₀ a ha) p hp) hdivsq
  exact ⟨hsafe a₀ ha₀, hsafe⟩

/-- A complete *unconditional* coarse height-dependent extension bound.
    The explicit finite prime-square wheel can be enormous and the
    asymptotic strength is not competitive with known analytic
    constructions; this is an elementary formal sieve bridge, NOT a
    resolution of the optimal-growth problem Erdős #1103.

    The factor 256 handles the exact one-per-prime rounding losses,
    so no short-window input is assumed. -/
theorem unconditional_coarse_extension
    (F : Finset ℕ) (hF : Erdos1103.FinitePrimeSquareCRT.SquarefreeSums F)
    (hne : F.Nonempty) (B : ℕ)
    (hB : F.max' hne ≤ B) :
    let K : ℕ := F.card + 1
    let P : Finset ℕ := (Finset.Icc 2 (16 * K)).filter Nat.Prime
    let Q : ℕ := ∏ p ∈ P, p ^ 2
    let n : ℕ := 256 * K * K * (B + F.max' hne + Q + 1)
    ∃ t : ℕ, B < t ∧ t ≤ B + n * Q ∧
      Erdos1103.FinitePrimeSquareCRT.LegalExtension F t := by
  classical
  let K : ℕ := F.card + 1
  let y : ℕ := 16 * K
  let P : Finset ℕ := (Finset.Icc 2 y).filter Nat.Prime
  let Q : ℕ := ∏ p ∈ P, p ^ 2
  let M : ℕ := F.max' hne
  let n : ℕ := 256 * K * K * (B + M + Q + 1)
  let U : ℕ := 2 * (B + (n + 1) * Q) + M
  change ∃ t : ℕ, B < t ∧ t ≤ B + n * Q ∧
    Erdos1103.FinitePrimeSquareCRT.LegalExtension F t
  have hK : 0 < K := by dsimp [K]; omega
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hTwo : (2 : ℕ) ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, Nat.prime_two⟩
    apply Finset.mem_Icc.mpr
    dsimp [y, K]
    omega
  have hM : ∀ a ∈ F, a ≤ M := by
    intro a ha
    exact Finset.le_max' F a ha
  let R : Finset ℕ := Erdos1103.PrimeSquareProgression.outsidePrimesUpTo P U
  have hR : ∀ p ∈ R, y < p ∧ p ≤ Nat.sqrt U := by
    intro p hpR
    have hpR' := Finset.mem_filter.mp hpR
    have hinterval : 2 ≤ p ∧ p ≤ Nat.sqrt U :=
      Finset.mem_Icc.mp hpR'.1
    obtain ⟨hp,hpout⟩ := hpR'.2
    have hpy : y < p := by
      by_contra hy
      have hpy' : p ≤ y := Nat.le_of_not_gt hy
      apply hpout
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpy'⟩,hp⟩
    exact ⟨hpy, hinterval.2⟩
  have hcardR : R.card ≤ Nat.sqrt U :=
    Erdos1103.ExplicitEndpointBudget.finite_cutoff_card_le_sqrt R U (by
      intro p hpR
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpR).1)
      exact hi)
  have hcardReal : (R.card : ℝ) ≤ (Nat.sqrt U : ℝ) := by
    exact_mod_cast hcardR
  have hnum :
      (K : ℝ) *
        ((n : ℝ) * 2 / (((16 * K : ℕ) : ℝ) + 1) +
          (Nat.sqrt U : ℝ)) < (n : ℝ) := by
    apply Erdos1103.ExplicitEndpointBudget.explicit_window_numeric_strict K B M Q U n hK
    · rfl
    · exact le_rfl
  have hnumNorm :
      (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y + 1)) +
          (Nat.sqrt U : ℝ)) < (n : ℝ) := by
    calc
      (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y + 1)) +
          (Nat.sqrt U : ℝ)) =
        (K : ℝ) *
          ((n : ℝ) * 2 / (((16 * K : ℕ) : ℝ) + 1) +
            (Nat.sqrt U : ℝ)) := by
              dsimp [y]
              push_cast
              ring
      _ < (n : ℝ) := hnum
  have hsum : (∑ p ∈ R, (F.card + 1) * (n / (p*p) + 1)) < n := by
    have htail :=
      Erdos1103.ReciprocalSquareTail.finite_division_square_with_rounding
        R F.card n y (Nat.sqrt U) hR
    have hmid :
        (((F.card + 1 : ℕ) : ℝ) *
          ((n : ℝ) * ((2 : ℝ) / (y+1)) +
            (R.card : ℝ))) ≤
          (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y+1)) +
            (Nat.sqrt U : ℝ)) := by
      change (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y+1)) +
          (R.card : ℝ)) ≤
        (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y+1)) +
          (Nat.sqrt U : ℝ))
      have hinner :
          (n : ℝ) * ((2 : ℝ) / (y+1)) + (R.card : ℝ) ≤
            (n : ℝ) * ((2 : ℝ) / (y+1)) + (Nat.sqrt U : ℝ) := by
        linarith only [hcardReal]
      exact mul_le_mul_of_nonneg_left hinner
        (by positivity)
    have hreal :
        (((∑ p ∈ R, (F.card + 1) * (n / (p*p) + 1) : ℕ) : ℝ)
          < (n : ℝ)) := by
      calc
        _ ≤ (((F.card + 1 : ℕ) : ℝ) *
            ((n : ℝ) * ((2 : ℝ) / (y+1)) +
              (R.card : ℝ))) := htail
        _ ≤ (K : ℝ) * ((n : ℝ) * ((2 : ℝ) / (y+1)) +
              (Nat.sqrt U : ℝ)) := hmid
        _ < (n : ℝ) := hnumNorm
    exact_mod_cast hreal
  obtain ⟨a₀,ha₀⟩ := hne
  have hneAgain : F.Nonempty := ⟨a₀,ha₀⟩
  let r : (p : ℕ) → ZMod (p ^ 2) :=
    fun p => (a₀ : ZMod (p ^ 2))
  have hlocal : ∀ p ∈ P,
      (r p + r p ≠ 0) ∧
        (∀ a ∈ F, r p + (a : ZMod (p ^ 2)) ≠ 0) := by
    intro p hp
    exact member_gives_locally_legal_residue F hF ha₀ (hP p hp)
  have hbudget : ∀ t₀ : ℕ, B < t₀ →
      t₀ ≤ B + Q →
      (∀ p ∈ P, (t₀ : ZMod (p ^ 2)) = r p) →
      Erdos1103.FinitePrimeSquareCRT.outsideSquareBadCount F P t₀ Q n < n := by
    intro t₀ ht₀ ht₀bound _
    have hu : 2 * (t₀ + n * Q) + M ≤ U := by
      have ht : t₀ + n*Q ≤ B+(n+1)*Q := by
        calc
          t₀ + n*Q ≤ (B+Q)+n*Q :=
            Nat.add_le_add_right ht₀bound _
          _ = B+(n+1)*Q := by ring
      dsimp [U]
      omega
    have hglobal := Erdos1103.PrimeSquareProgression.outside_square_tail_global_finite_bound
      F P hP hTwo M U Q t₀ n hM (by omega) (by rfl) hu
    have hbadEq :
        Erdos1103.FinitePrimeSquareCRT.outsideSquareBadCount F P t₀ Q n =
          (Erdos1103.PrimeSquareProgression.outsideAllPrimeBadIndices F P Q t₀ n).card := by
      rfl
    rw [hbadEq]
    have hsumR :
        (∑ p ∈ Erdos1103.PrimeSquareProgression.outsidePrimesUpTo P U,
          (F.card + 1) * (n / (p*p) + 1)) < n := by
      simpa only [R] using hsum
    exact lt_of_le_of_lt hglobal hsumR
  exact Erdos1103.FinitePrimeSquareCRT.legal_extension_of_outside_square_budget
    F hF hneAgain P hP r B n hB hlocal
      (by simpa only [Q] using hbudget)

#print axioms member_gives_locally_legal_residue
#print axioms unconditional_coarse_extension

end Erdos1103.CoarseExtension
