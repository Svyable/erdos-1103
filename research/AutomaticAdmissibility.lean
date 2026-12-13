import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
-- Local proof-valued NeZero instances are required to use Fintype (ZMod (p^2)).
set_option linter.style.haveILetI false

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


/-! ## Quantitative finite-prime extension geometry

This section is independent of the analytic sieve. It proves a *real*
nonempty local supply rather than assuming compatible residue labels.
For odd primes p with p² > 2|F|+1, the classes 0, F and -F cannot
cover ZMod(p²). The chosen unused class grows the local projection.
-/

/-- The exact three-fold exclusion for simultaneously creating a
    new occupied residue while avoiding zero and additive opposites. -/
noncomputable def forbiddenSquareClasses (F : Finset ℕ) (p : ℕ) :
    Finset (ZMod (p ^ 2)) := by
  classical
  exact insert 0
    ((F.image (fun a : ℕ => (a : ZMod (p ^ 2)))) ∪
     (F.image (fun a : ℕ => -(a : ZMod (p ^ 2)))))

/-- The union bound is completely uniform in the actual residue
    pattern; collisions can only *decrease* its cardinality. -/
theorem forbiddenSquareClasses_card_le (F : Finset ℕ) (p : ℕ) :
    (forbiddenSquareClasses F p).card ≤ 2 * F.card + 1 := by
  classical
  let R : Finset (ZMod (p ^ 2)) :=
    F.image (fun a : ℕ => (a : ZMod (p ^ 2)))
  let N : Finset (ZMod (p ^ 2)) :=
    F.image (fun a : ℕ => -(a : ZMod (p ^ 2)))
  have hi : (insert (0 : ZMod (p ^ 2)) (R ∪ N)).card ≤
      (R ∪ N).card + 1 := Finset.card_insert_le _ _
  have hu : (R ∪ N).card ≤ R.card + N.card :=
    Finset.card_union_le _ _
  have hr : R.card ≤ F.card := Finset.card_image_le
  have hn : N.card ≤ F.card := Finset.card_image_le
  change (insert (0 : ZMod (p ^ 2)) (R ∪ N)).card ≤
    2 * F.card + 1
  omega

/-- A true missing residue class exists at every prime square
    larger than the three-fold exclusion budget. The prime/odd
    inputs are retained to match the saturation-sieve contract.
    No assumptions about independent residue choices are made. -/
theorem fresh_class_of_budget (F : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (_hpodd : p ≠ 2)
    (hbudget : 2 * F.card + 1 < p ^ 2) :
    ∃ x : ZMod (p ^ 2), x ≠ 0 ∧
      (∀ a ∈ F, x ≠ (a : ZMod (p ^ 2)) ∧
                  x ≠ -(a : ZMod (p ^ 2))) := by
  classical
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hsmall : (forbiddenSquareClasses F p).card <
      (Finset.univ : Finset (ZMod (p ^ 2))).card := by
    have hc := forbiddenSquareClasses_card_le F p
    have htotal :
        (Finset.univ : Finset (ZMod (p ^ 2))).card = p ^ 2 := by
      simp
    omega
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨x, ?_, ?_⟩
  · intro hz
    apply hx
    rw [hz]
    exact Finset.mem_insert_self _ _
  · intro a ha
    constructor
    · intro heq
      apply hx
      rw [heq]
      unfold forbiddenSquareClasses
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · intro heq
      apply hx
      rw [heq]
      unfold forbiddenSquareClasses
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

/-- Every fresh local class supplied by the quantitative budget
    avoids all mixed-square obstructions and genuinely increases
    the cardinality of the occupied mod-p² projection by one.
    This does not yet give one *integer* working at all primes. -/
theorem fresh_class_increases_projection (F : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hpodd : p ≠ 2)
    (hbudget : 2 * F.card + 1 < p ^ 2) :
    ∃ x : ZMod (p ^ 2), x ≠ 0 ∧
      (∀ a ∈ F, x + (a : ZMod (p ^ 2)) ≠ 0) ∧
      (insert x (F.image (fun a : ℕ => (a : ZMod (p ^ 2))))).card =
        (F.image (fun a : ℕ => (a : ZMod (p ^ 2)))).card + 1 := by
  classical
  obtain ⟨x, hx0, hx⟩ := fresh_class_of_budget F p hp hpodd hbudget
  refine ⟨x, hx0, ?_, ?_⟩
  · intro a ha hsum
    have hneg : x = -(a : ZMod (p ^ 2)) := by
      calc
        x = x + (a : ZMod (p ^ 2)) - (a : ZMod (p ^ 2)) := by simp
        _ = -(a : ZMod (p ^ 2)) := by rw [hsum]; simp
    exact (hx a ha).2 hneg
  · have hnot : x ∉ F.image (fun a : ℕ => (a : ZMod (p ^ 2))) := by
      intro hmem
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
      exact (hx a ha).1 heq.symm
    exact Finset.card_insert_of_notMem hnot

#print axioms forbiddenSquareClasses_card_le
#print axioms fresh_class_of_budget
#print axioms fresh_class_increases_projection


/-! ## Complete finite local saturation dichotomy at every prime

This is *only* a statement about residue classes, not the existence of
a single integer satisfying the choices at all primes. The exact
cardinality bound closes the small-prime as well as large-prime cases. -/

/-- Actual projection modulo the square of a prime. -/
noncomputable def squareProjection (F : Finset ℕ) (p : ℕ) :
    Finset (ZMod (p ^ 2)) := by
  classical
  exact F.image (fun a : ℕ => (a : ZMod (p ^ 2)))

/-- A legal finite set uses at most one representative of each
    opposite nonzero pair of residues, for ANY prime (including 2).
    No nonemptiness, growth, or cutoff assumption is needed. -/
theorem legal_projection_card_bound (F : Finset ℕ)
    (hF : SquarefreeSums F) (p : ℕ) (hp : p.Prime) :
    (squareProjection F p).card ≤ (p ^ 2 - 1) / 2 := by
  classical
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let R : Finset (ZMod (p ^ 2)) := squareProjection F p
  let N : Finset (ZMod (p ^ 2)) := R.image (fun z => -z)
  have hzeroR : (0 : ZMod (p ^ 2)) ∉ R := by
    intro hz
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hz
    have hdiag : ∀ a ∈ F, Squarefree (a + a) := by
      intro b hb
      exact hF b hb b hb
    exact (diagonal_prime_square_nonzero F hdiag hp ha) haz
  have hzeroN : (0 : ZMod (p ^ 2)) ∉ N := by
    intro hz
    obtain ⟨z, hzR, hneg⟩ := Finset.mem_image.mp hz
    have hz0 : z = 0 := neg_eq_zero.mp hneg
    exact hzeroR (by simpa only [hz0] using hzR)
  have hdis : Disjoint R N := by
    apply Finset.disjoint_left.mpr
    intro z hzR hzN
    obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp hzR
    obtain ⟨w, hwR, hzw⟩ := Finset.mem_image.mp hzN
    obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hwR
    have hab : (a : ZMod (p ^ 2)) = -(b : ZMod (p ^ 2)) := by
      calc
        (a : ZMod (p ^ 2)) = z := hza
        _ = -w := hzw.symm
        _ = -(b : ZMod (p ^ 2)) := by rw [hwb]
    exact (legal_no_opposite F hF hp ha hb) hab
  have hnot : (0 : ZMod (p ^ 2)) ∉ R ∪ N := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hzeroR, hzeroN⟩
  have hnegCard : N.card = R.card := by
    dsimp [N]
    exact Finset.card_image_of_injective R neg_injective
  have hunion : (R ∪ N).card = R.card + N.card :=
    Finset.card_union_of_disjoint hdis
  have hin := Finset.card_insert_of_notMem hnot
  have hle :
      (insert (0 : ZMod (p ^ 2)) (R ∪ N)).card ≤
        (Finset.univ : Finset (ZMod (p ^ 2))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have htotal :
      (Finset.univ : Finset (ZMod (p ^ 2))).card = p ^ 2 := by
    simp
  change R.card ≤ (p ^ 2 - 1) / 2
  omega

/-- For an arbitrary finite set R of prime-square residues,
    a cardinality budget below the modulus produces one class
    outside 0, R, and -R. This does not require R to be legal. -/
theorem fresh_residue_card_budget (p : ℕ) (hp : p.Prime)
    (R : Finset (ZMod (p ^ 2)))
    (hbudget : 2 * R.card + 1 < p ^ 2) :
    ∃ x : ZMod (p ^ 2), x ≠ 0 ∧
      ∀ z ∈ R, x ≠ z ∧ x ≠ -z := by
  classical
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let N : Finset (ZMod (p ^ 2)) := R.image (fun z => -z)
  let U : Finset (ZMod (p ^ 2)) := insert 0 (R ∪ N)
  have hi : U.card ≤ (R ∪ N).card + 1 := Finset.card_insert_le _ _
  have hu : (R ∪ N).card ≤ R.card + N.card := Finset.card_union_le _ _
  have hn : N.card ≤ R.card := Finset.card_image_le
  have hc : U.card ≤ 2 * R.card + 1 := by omega
  have htotal :
      (Finset.univ : Finset (ZMod (p ^ 2))).card = p ^ 2 := by
    simp
  have hsmall : U.card <
      (Finset.univ : Finset (ZMod (p ^ 2))).card := by omega
  obtain ⟨x, _, hxU⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    exact hxU (by
      change x ∈ insert (0 : ZMod (p ^ 2)) (R ∪ N)
      rw [hx0]
      exact Finset.mem_insert_self _ _)
  · intro z hz
    constructor
    · intro hx
      apply hxU
      change x ∈ insert (0 : ZMod (p ^ 2)) (R ∪ N)
      rw [hx]
      exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hz))
    · intro hx
      apply hxU
      change x ∈ insert (0 : ZMod (p ^ 2)) (R ∪ N)
      rw [hx]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))

/-- Complete local saturation step. From ANY actual legal nonempty
    finite prefix, for EVERY prime square one can pick a residue x
    which is locally legal and increases the projection to its
    maximum possible size (or leaves an already saturated projection).
    This theorem does NOT supply one integer realizing all such choices. -/
theorem local_saturation_choice (F : Finset ℕ)
    (hF : SquarefreeSums F) (hne : F.Nonempty)
    (p : ℕ) (hp : p.Prime) :
    ∃ x : ZMod (p ^ 2), x ≠ 0 ∧
      (∀ a ∈ F, x + (a : ZMod (p ^ 2)) ≠ 0) ∧
      (insert x (squareProjection F p)).card =
        min ((squareProjection F p).card + 1) ((p ^ 2 - 1) / 2) := by
  classical
  let R : Finset (ZMod (p ^ 2)) := squareProjection F p
  let h : ℕ := (p ^ 2 - 1) / 2
  have hr : R.card ≤ h := legal_projection_card_bound F hF p hp
  by_cases hsat : R.card = h
  · obtain ⟨a0, ha0⟩ := hne
    let x : ZMod (p ^ 2) := a0
    have hx0 : x ≠ 0 := by
      exact diagonal_prime_square_nonzero F
        (fun a ha => hF a ha a ha) hp ha0
    have hxR : x ∈ R := Finset.mem_image.mpr ⟨a0, ha0, rfl⟩
    refine ⟨x, hx0, ?_, ?_⟩
    · intro a ha hz
      have hbad : (a0 : ZMod (p ^ 2)) = -(a : ZMod (p ^ 2)) := by
        calc
          (a0 : ZMod (p ^ 2)) =
              (a0 : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) -
                (a : ZMod (p ^ 2)) := by simp
          _ = -(a : ZMod (p ^ 2)) := by
            change (a0 : ZMod (p ^ 2)) + (a : ZMod (p ^ 2)) = 0 at hz
            rw [hz]
            simp
      exact (legal_no_opposite F hF hp ha0 ha) hbad
    · have hc := Finset.card_insert_of_mem hxR
      change (insert x R).card = min (R.card + 1) h
      rw [hc]
      omega
  · have hlt : R.card < h := by omega
    have hbudget : 2 * R.card + 1 < p ^ 2 := by
      have hh : h = (p ^ 2 - 1) / 2 := rfl
      omega
    obtain ⟨x, hx0, hx⟩ := fresh_residue_card_budget p hp R hbudget
    have hxNotR : x ∉ R := by
      intro hxR
      exact (hx x hxR).1 rfl
    refine ⟨x, hx0, ?_, ?_⟩
    · intro a ha hz
      have haR : (a : ZMod (p ^ 2)) ∈ R :=
        Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hbad : x = -(a : ZMod (p ^ 2)) := by
        calc
          x = x + (a : ZMod (p ^ 2)) - (a : ZMod (p ^ 2)) := by simp
          _ = -(a : ZMod (p ^ 2)) := by rw [hz]; simp
      exact (hx _ haR).2 hbad
    · have hc := Finset.card_insert_of_notMem hxNotR
      change (insert x R).card = min (R.card + 1) h
      rw [hc]
      omega

#print axioms legal_projection_card_bound
#print axioms fresh_residue_card_budget
#print axioms local_saturation_choice

#print axioms member_squarefree
#print axioms diagonal_prime_square_nonzero
#print axioms diagonal_implies_admissible
#print axioms legal_implies_admissible
#print axioms legal_no_opposite
#print axioms extension_implies_admissible

end Erdos1103.AutomaticAdmissibility
