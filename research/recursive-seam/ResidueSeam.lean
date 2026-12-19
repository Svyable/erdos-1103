import Lean

namespace Erdos1103.ResidueSeam

def Shadow (m : Nat) (A : Nat → Prop) (r : Nat) : Prop :=
  ∃ a, A a ∧ a % m = r

def Clean (m : Nat) (A : Nat → Prop) : Prop :=
  ∀ a b, A a → A b → ¬ m ∣ a + b

def Cross (m : Nat) (A B : Nat → Prop) : Prop :=
  ∀ a b, A a → B b → ¬ m ∣ a + b

theorem cross_iff_shadow (m : Nat) (A B : Nat → Prop) :
    Cross m A B ↔ Cross m (Shadow m A) (Shadow m B) := by
  constructor
  · rintro h r s ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hbad
    apply h a b ha hb
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hbad
  · intro h a b ha hb hbad
    apply h (a % m) (b % m) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hbad

theorem clean_split (m : Nat) (A B : Nat → Prop) :
    Clean m (fun a => A a ∨ B a) ↔
      Clean m A ∧ Clean m B ∧ Cross m (Shadow m A) (Shadow m B) := by
  constructor
  · intro h
    exact ⟨fun a b ha hb => h a b (.inl ha) (.inl hb),
      fun a b ha hb => h a b (.inr ha) (.inr hb),
      (cross_iff_shadow m A B).mp (fun a b ha hb => h a b (.inl ha) (.inr hb))⟩
  · rintro ⟨ha, hb, hc⟩ a b (hA | hB) (hA' | hB')
    · exact ha a b hA hA'
    · exact (cross_iff_shadow m A B).mpr hc a b hA hB'
    · rw [Nat.add_comm]
      exact (cross_iff_shadow m A B).mpr hc b a hA' hB
    · exact hb a b hB hB'

/-- For each nonzero residue, at least one side of its opposite pair is occupied. -/
def Saturated (m : Nat) (A : Nat → Prop) : Prop :=
  ∀ r, 0 < r → r < m → Shadow m A r ∨ Shadow m A (m-r)

/-- Once one side saturates, the other side may reuse its residues but cannot
introduce a genuinely new residue, even after arbitrary internal subdivision. -/
theorem saturated_no_new_classes {m : Nat} (hm : 0 < m)
    {A B : Nat → Prop} (ha : Clean m A) (hs : Saturated m A) (hb : Clean m B) :
    Cross m (Shadow m A) (Shadow m B) ↔
      (∀ r, Shadow m B r → Shadow m A r) := by
  constructor
  · intro hx r hBr
    obtain ⟨b, hB, he⟩ := hBr
    have hr : r < m := he ▸ Nat.mod_lt b hm
    have hne : r ≠ 0 := by
      intro h0
      have hd : m ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (he.trans h0)
      exact hb b b hB hB (Nat.dvd_add hd hd)
    rcases hs r (by omega) hr with hA | hOpp
    · exact hA
    · exfalso
      apply hx (m-r) r hOpp ⟨b, hB, he⟩
      rw [show m-r+r = m by omega]
      exact Nat.dvd_refl m
  · intro h r s hr hs'
    exact (cross_iff_shadow m A A).mp ha r s hr (h s hs')

/-- Occupy one side of every nonzero, non-self-opposite residue pair.
Unlike `Saturated`, this is compatible with cleanliness for even moduli. -/
def AdmissiblySaturated (m : Nat) (A : Nat → Prop) : Prop :=
  ∀ r, 0 < r → r < m → r ≠ m-r → Shadow m A r ∨ Shadow m A (m-r)

/-- A clean class cannot occupy a self-opposite residue. Thus the
saturation reduction also works for even square moduli. -/
theorem admissiblySaturated_no_new_classes {m : Nat} (hm : 0 < m)
    {A B : Nat → Prop} (ha : Clean m A) (hs : AdmissiblySaturated m A) (hb : Clean m B) :
    Cross m (Shadow m A) (Shadow m B) ↔
      (∀ r, Shadow m B r → Shadow m A r) := by
  constructor
  · intro hx r hBr
    obtain ⟨b, hB, he⟩ := hBr
    have hr : r < m := he ▸ Nat.mod_lt b hm
    have hclean := (cross_iff_shadow m B B).mp hb
    have hne : r ≠ 0 := by
      intro h0
      exact hclean r r ⟨b, hB, he⟩ ⟨b, hB, he⟩ (by simp [h0])
    have hnotSelf : r ≠ m-r := by
      intro hself
      apply hclean r r ⟨b, hB, he⟩ ⟨b, hB, he⟩
      rw [show r + r = m by omega]
      exact Nat.dvd_refl m
    rcases hs r (by omega) hr hnotSelf with hA | hOpp
    · exact hA
    · exfalso
      apply hx (m-r) r hOpp ⟨b, hB, he⟩
      rw [show m-r+r = m by omega]
      exact Nat.dvd_refl m
  · intro h r s hr hs'
    exact (cross_iff_shadow m A A).mp ha r s hr (h s hs')

/-- At modulus four, the old saturation test is vacuous in the clean case,
whereas the admissible test recognizes the occupied class of 1. -/
theorem even_saturation_control :
    Clean 4 (fun a => a = 1) ∧ AdmissiblySaturated 4 (fun a => a = 1) ∧
    (∀ A, Clean 4 A → ¬ Saturated 4 A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b rfl rfl
    decide
  · intro r hp hr hn
    have h : r = 1 ∨ r = 3 := by omega
    rcases h with rfl | rfl
    · exact .inl ⟨1, rfl, rfl⟩
    · exact .inr ⟨1, rfl, rfl⟩
  · intro A ha h
    have h2 : Shadow 4 A 2 := (h 2 (by decide) (by decide)).elim id id
    exact (cross_iff_shadow 4 A A).mp ha 2 2 h2 h2 (by decide)

def SquareClean (A : Nat → Prop) : Prop :=
  ∀ d ≥ 2, Clean (d*d) A

theorem square_clean_split (A B : Nat → Prop) :
    SquareClean (fun a => A a ∨ B a) ↔
      SquareClean A ∧ SquareClean B ∧
      (∀ d ≥ 2, Cross (d*d) (Shadow (d*d) A) (Shadow (d*d) B)) := by
  constructor
  · intro h
    exact ⟨fun d hd => ((clean_split (d*d) A B).mp (h d hd)).1,
      fun d hd => ((clean_split (d*d) A B).mp (h d hd)).2.1,
      fun d hd => ((clean_split (d*d) A B).mp (h d hd)).2.2⟩
  · rintro ⟨ha, hb, hx⟩ d hd
    exact (clean_split (d*d) A B).mpr ⟨ha d hd, hb d hd, hx d hd⟩

/-- Two leaves which are genuinely squarefree in isolation, but not after gluing. -/
theorem square_seam_is_necessary :
    SquareClean (fun n => n = 1) ∧ SquareClean (fun n => n = 17) ∧
      ¬ SquareClean (fun n => n = 1 ∨ n = 17) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro d hd a b rfl rfl hbad
    have hbig := Nat.mul_le_mul hd hd
    have hsmall := Nat.le_of_dvd (show 0 < 1+1 by decide) hbad
    omega
  · rintro d hd a b rfl rfl hbad
    have hsmall := Nat.le_of_dvd (show 0 < 17+17 by decide) hbad
    have hlt : d < 6 := by
      apply Nat.lt_of_not_ge
      intro h
      have hbig := Nat.mul_le_mul h h
      omega
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ _ ∣ 17+17) hbad
  · intro h
    exact h 3 (by decide) 1 17 (.inl rfl) (.inr rfl) (by decide)

end Erdos1103.ResidueSeam


#print axioms Erdos1103.ResidueSeam.cross_iff_shadow
#print axioms Erdos1103.ResidueSeam.clean_split
#print axioms Erdos1103.ResidueSeam.saturated_no_new_classes
#print axioms Erdos1103.ResidueSeam.square_clean_split
#print axioms Erdos1103.ResidueSeam.square_seam_is_necessary

#print axioms Erdos1103.ResidueSeam.admissiblySaturated_no_new_classes
#print axioms Erdos1103.ResidueSeam.even_saturation_control
