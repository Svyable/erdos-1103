import ResidueSeam

namespace Erdos1103.ResidueSeam

/-- The cross-block search only checks square moduli up to the sum of the
two endpoint bounds. Strict positivity excludes the exceptional sum zero. -/
theorem bounded_cross_iff {A B : Nat → Prop} {U V : Nat}
    (bounds : ∀ a b, A a → B b → 0 < a + b ∧ a + b ≤ U + V) :
    (∀ d ≥ 2, Cross (d*d) A B) ↔
      ∀ d ≥ 2, d*d ≤ U + V → Cross (d*d) (Shadow (d*d) A) (Shadow (d*d) B) := by
  constructor
  · intro h d hd _
    exact (cross_iff_shadow _ _ _).mp (h d hd)
  · intro h d hd a b ha hb hdiv
    obtain ⟨hp, hab⟩ := bounds a b ha hb
    have hc := Nat.le_trans (Nat.le_of_dvd hp hdiv) hab
    exact (cross_iff_shadow _ _ _).mpr (h d hd hc) a b ha hb hdiv

/-- With both child certificates checked, the parent uses the tighter
cross-specific bound rather than twice the larger endpoint. -/
theorem squareClean_union_iff_bounded_seam {A B : Nat → Prop} {U V : Nat}
    (ha : SquareClean A) (hb : SquareClean B)
    (bounds : ∀ a b, A a → B b → 0 < a + b ∧ a + b ≤ U + V) :
    SquareClean (fun n => A n ∨ B n) ↔
      ∀ d ≥ 2, d*d ≤ U + V → Cross (d*d) (Shadow (d*d) A) (Shadow (d*d) B) := by
  constructor
  · intro h d hd _
    exact ((square_clean_split A B).mp h).2.2 d hd
  · intro h
    refine (square_clean_split A B).mpr ⟨ha, hb, ?_⟩
    intro d hd
    exact (cross_iff_shadow _ _ _).mp ((bounded_cross_iff bounds).mpr h d hd)

private theorem singleton_one_clean : SquareClean (fun a => a = 1) :=
  square_seam_is_necessary.1

private theorem singleton_three_clean : SquareClean (fun a => a = 3) := by
  rintro d hd a b rfl rfl hdiv
  have hs := Nat.le_of_dvd (show 0 < 3 + 3 by decide) hdiv
  have he : d = 2 := by
    apply Nat.le_antisymm _ hd
    by_cases h₃ : 3 ≤ d
    · have := Nat.mul_le_mul h₃ h₃
      omega
    · omega
  subst d
  exact (by decide : ¬ 2*2 ∣ 3 + 3) hdiv

/-- Using a strict cutoff would miss the bad seam between 1 and 3. -/
theorem equality_cutoff_control :
    SquareClean (fun a => a = 1) ∧ SquareClean (fun a => a = 3) ∧
    (∀ d ≥ 2, d*d < 1+3 →
      Cross (d*d) (Shadow (d*d) (fun a => a = 1)) (Shadow (d*d) (fun a => a = 3))) ∧
    ¬ SquareClean (fun a => a = 1 ∨ a = 3) := by
  refine ⟨singleton_one_clean, singleton_three_clean, ?_, ?_⟩
  · intro d hd hlt
    have := Nat.mul_le_mul hd hd
    omega
  · intro h
    exact h 2 (by decide) 1 3 (.inl rfl) (.inr rfl) (by decide)

end Erdos1103.ResidueSeam

#print axioms Erdos1103.ResidueSeam.bounded_cross_iff
#print axioms Erdos1103.ResidueSeam.squareClean_union_iff_bounded_seam
#print axioms Erdos1103.ResidueSeam.equality_cutoff_control
