import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1103.ExplicitEndpointBudget

/-!
# Explicit numerical square-root cutoff and endpoint window

The reciprocal-square tail is already proved in the parent PR.
The last numerical wall is making an explicit positive contribution
2 K n/(16K+1) plus a square-root rounding term K sqrt(U)
STRICTLY smaller than n, while U itself depends on nQ.
These statements involve only arithmetic and are unconditional.
-/

/-- An arbitrary finite set of possible prime obstructions between
2 and sqrt U has cardinality at most sqrt U. No PNT is used. -/
theorem finite_cutoff_card_le_sqrt
    (R : Finset ℕ) (U : ℕ)
    (hR : ∀ p ∈ R, 2 ≤ p ∧ p ≤ Nat.sqrt U) :
    R.card ≤ Nat.sqrt U := by
  classical
  have hsub : R ⊆ Finset.Icc 2 (Nat.sqrt U) := by
    intro p hp
    exact Finset.mem_Icc.mpr (hR p hp)
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_Icc] at hc
  omega

/-- An explicit window length 256 K²(B+M+Q+1) absorbs both
the reciprocal tail (once the wheel includes all primes through 16K)
and the sqrt(U) rounding loss. This is the actual simultaneous
endpoint dependence: U can grow with nQ.

The statement itself has NO unknown numeric parameter or
existential hypothesis. It is strict, uniform in every
positive K, and holds for arbitrary B,M,Q≥0. -/
theorem explicit_window_numeric_strict
    (K B M Q U n : ℕ) (hK : 0 < K)
    (hn : n = 256*K*K*(B+M+Q+1))
    (hU : U ≤ 2*(B+(n+1)*Q)+M) :
    (K : ℝ) *
      ((n : ℝ) * 2 / (((16*K : ℕ) : ℝ) + 1) +
        (Nat.sqrt U : ℝ)) < (n : ℝ) := by
  let V : ℕ := B+M+Q+1
  have hV : 1 ≤ V := by dsimp [V]; omega
  have hB : B ≤ V := by dsimp [V]; omega
  have hM : M ≤ V := by dsimp [V]; omega
  have hQ : Q ≤ V := by dsimp [V]; omega
  have hKV : 1 ≤ K*K*V := by
    calc
      1 = 1*1*1 := by norm_num
      _ ≤ K*K*V := by gcongr <;> omega
  have hn256 : 256 ≤ n := by
    calc
      256 = 256*1 := by simp
      _ ≤ 256*(K*K*V) := Nat.mul_le_mul_left 256 hKV
      _ = n := by rw [hn]; dsimp [V]; ring
  have hUbound : U ≤ (32*K*V)^2 := by
    calc
      U ≤ 2*(B+(n+1)*Q)+M := hU
      _ ≤ 2*(V+(n+1)*V)+V := by gcongr
      _ = (2*n+5)*V := by ring
      _ ≤ (4*n)*V := by
        apply Nat.mul_le_mul_right V
        omega
      _ = (32*K*V)^2 := by rw [hn]; dsimp [V]; ring
  have hSQ : Nat.sqrt U ≤ 32*K*V := by
    calc
      Nat.sqrt U ≤ Nat.sqrt ((32*K*V)^2) :=
        Nat.sqrt_le_sqrt hUbound
      _ = 32*K*V := Nat.sqrt_eq' _
  have hSQreal : (Nat.sqrt U : ℝ) ≤ ((32*K*V : ℕ) : ℝ) := by
    exact_mod_cast hSQ
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 256) hn256)
  have hden : 0 < 16*(K : ℝ)+1 := by positivity
  have hfirst :
      (K : ℝ) * ((n : ℝ)*2/(((16*K : ℕ) : ℝ)+1))
        ≤ (n : ℝ)/8 := by
    have hcalc :
        (2*(K : ℝ)*(n : ℝ))/(16*(K : ℝ)+1)
          ≤ (n : ℝ)/8 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [le_of_lt hnReal]
    calc
      (K : ℝ) * ((n : ℝ)*2/(((16*K : ℕ) : ℝ)+1))
          = (2*(K : ℝ)*(n : ℝ))/(16*(K : ℝ)+1) := by
            push_cast
            ring
      _ ≤ (n : ℝ)/8 := hcalc
  have hsecond :
      (K : ℝ) * (Nat.sqrt U : ℝ) ≤ (n : ℝ)/8 := by
    calc
      (K : ℝ) * (Nat.sqrt U : ℝ)
          ≤ (K : ℝ) * ((32*K*V : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hSQreal (by positivity)
      _ = (n : ℝ)/8 := by
        rw [hn]
        dsimp [V]
        push_cast
        ring
  have hquarter :
      (K : ℝ) * ((n : ℝ)*2/(((16*K : ℕ) : ℝ)+1) +
          (Nat.sqrt U : ℝ)) ≤ (n : ℝ)/4 := by
    calc
      (K : ℝ) * ((n : ℝ)*2/(((16*K : ℕ) : ℝ)+1) +
          (Nat.sqrt U : ℝ))
          = (K : ℝ)*((n : ℝ)*2/(((16*K : ℕ) : ℝ)+1)) +
            (K : ℝ)*(Nat.sqrt U : ℝ) := by ring
      _ ≤ (n : ℝ)/8+(n : ℝ)/8 := add_le_add hfirst hsecond
      _ = (n : ℝ)/4 := by ring
  nlinarith

#print axioms finite_cutoff_card_le_sqrt
#print axioms explicit_window_numeric_strict

end Erdos1103.ExplicitEndpointBudget
