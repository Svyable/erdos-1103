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

private theorem sum_eq_modulus {m u v : Nat} (hu : u < m) (hv : v < m)
    (hpos : 0 < u + v) (hd : m ∣ u + v) : u + v = m := by
  obtain ⟨k, hk⟩ := hd
  have h0 : k ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hk
    omega
  have h1 : k ≤ 1 := by
    by_cases h : k ≤ 1
    · exact h
    · have ht := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
      omega
  have he : k = 1 := by omega
  simpa [he] using hk

/-- A new legal residue is exactly a choice of side in an unoccupied opposite
pair. This is local at one modulus and does not assert simultaneous lifts. -/
theorem fresh_singleton_iff_empty_pair {m r : Nat} {A : Nat → Prop}
    (ha : Clean m A) (hr : 0 < r) (hlt : r < m) (hself : r ≠ m-r) :
    (Clean m (fun a => A a ∨ a = r) ∧ ¬ Shadow m A r) ↔
      (¬ Shadow m A r ∧ ¬ Shadow m A (m-r)) := by
  have hm : 0 < m := by omega
  constructor
  · rintro ⟨hclean, hfresh⟩
    refine ⟨hfresh, ?_⟩
    rintro ⟨a, ha', hmod⟩
    have hc := (cross_iff_shadow m _ _).mp hclean
    apply hc (m-r) r ⟨a, .inl ha', hmod⟩ ⟨r, .inr rfl, Nat.mod_eq_of_lt hlt⟩
    rw [show m-r+r = m by omega]
    exact Nat.dvd_refl m
  · rintro ⟨hfresh, hopp⟩
    refine ⟨(clean_split m A (fun a => a = r)).mpr ⟨ha, ?_, ?_⟩, hfresh⟩
    · rintro _ _ rfl rfl hd
      have hs := sum_eq_modulus hlt hlt (by omega) hd
      exact hself (by omega)
    · rintro u v ⟨a, ha', hmod⟩ ⟨b, hb, hmod'⟩ hd
      have hu : u < m := hmod ▸ Nat.mod_lt a hm
      have hv : v = r := by rw [← hmod', hb, Nat.mod_eq_of_lt hlt]
      rw [hv] at hd
      have hs := sum_eq_modulus hu hlt (by omega) hd
      exact hopp ⟨a, ha', hmod.trans (by omega)⟩

/-- Saturation is not just sufficient: it is the exact local obstruction to
adding a fresh residue, once self-opposite classes are discarded. -/
theorem admissiblySaturated_iff_no_fresh_singleton {m : Nat} {A : Nat → Prop}
    (ha : Clean m A) :
    AdmissiblySaturated m A ↔ ∀ r, 0 < r → r < m → r ≠ m-r →
      ¬ (Clean m (fun a => A a ∨ a = r) ∧ ¬ Shadow m A r) := by
  constructor
  · intro hs r hr hlt hself h
    obtain ⟨h₁, h₂⟩ := (fresh_singleton_iff_empty_pair ha hr hlt hself).mp h
    exact (hs r hr hlt hself).elim h₁ h₂
  · classical
    intro h r hr hlt hself
    by_cases h₁ : Shadow m A r
    · exact .inl h₁
    · by_cases h₂ : Shadow m A (m-r)
      · exact .inr h₂
      · exact (h r hr hlt hself ((fresh_singleton_iff_empty_pair ha hr hlt hself).mpr
          ⟨h₁, h₂⟩)).elim

end Erdos1103.ResidueSeam

#print axioms Erdos1103.ResidueSeam.bounded_cross_iff
#print axioms Erdos1103.ResidueSeam.squareClean_union_iff_bounded_seam
#print axioms Erdos1103.ResidueSeam.equality_cutoff_control

#print axioms Erdos1103.ResidueSeam.fresh_singleton_iff_empty_pair
#print axioms Erdos1103.ResidueSeam.admissiblySaturated_iff_no_fresh_singleton
