import Erdos1103.Research.CoarseExtension
import Mathlib.Tactic

set_option autoImplicit false

namespace Erdos1103.InfiniteConstruction

open Erdos1103.FinitePrimeSquareCRT

/-!
# From the certified finite extension to actual infinite sequences

This integrates the exact-head green unconditional coarse finite
extension theorem from PR #17 into an infinite chain. Every term
is an ACTUAL natural number, all repeated and distinct pair sums
are squarefree, and every preassigned legal seed extends to an
infinite sequence. This does not improve published growth bounds.
-/

/-- A legal finite prefix together with an explicit upper endpoint. -/
structure Prefix where
  carrier : Finset ℕ
  valid : SquarefreeSums carrier
  nonempty' : carrier.Nonempty
  ceiling : ℕ
  ceiling_spec : ∀ a ∈ carrier, a ≤ ceiling

/-- Every state has a legal extension beyond its current ceiling:
no unproved local congruence or tail-density input is required. -/
theorem exists_larger_legal_term (s : Prefix) :
    ∃ t : ℕ, s.ceiling < t ∧ SquarefreeSums (insert t s.carrier) := by
  have hB : s.carrier.max' s.nonempty' ≤ s.ceiling :=
    Finset.max'_le s.carrier s.nonempty' s.ceiling s.ceiling_spec
  obtain ⟨t,ht,_,hext⟩ :=
    Erdos1103.CoarseExtension.unconditional_coarse_extension
      s.carrier s.valid s.nonempty' s.ceiling hB
  exact ⟨t,ht,hext.2⟩

/-- Choose a genuine larger legal integer. The only nonconstructivity
is the standard classical choice used to select the certified witness. -/
noncomputable def nextTerm (s : Prefix) : ℕ :=
  Classical.choose (exists_larger_legal_term s)

theorem nextTerm_gt (s : Prefix) :
    s.ceiling < nextTerm s :=
  (Classical.choose_spec (exists_larger_legal_term s)).1

theorem nextTerm_valid (s : Prefix) :
    SquarefreeSums (insert (nextTerm s) s.carrier) :=
  (Classical.choose_spec (exists_larger_legal_term s)).2

theorem nextTerm_not_mem (s : Prefix) :
    nextTerm s ∉ s.carrier := by
  intro hmem
  have hle := s.ceiling_spec (nextTerm s) hmem
  exact (not_lt_of_ge hle) (nextTerm_gt s)

/-- The successor state retains all previous elements and raises
the endpoint strictly, with all pair sums still squarefree. -/
noncomputable def next (s : Prefix) : Prefix :=
  { carrier := insert (nextTerm s) s.carrier
    valid := nextTerm_valid s
    nonempty' := ⟨nextTerm s, Finset.mem_insert_self _ _⟩
    ceiling := nextTerm s
    ceiling_spec := by
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · exact le_of_eq h
      · exact (s.ceiling_spec a h).trans (le_of_lt (nextTerm_gt s)) }

theorem next_ceiling_gt (s : Prefix) :
    s.ceiling < (next s).ceiling :=
  nextTerm_gt s

theorem next_contains (s : Prefix) :
    s.carrier ⊆ (next s).carrier := by
  intro a ha
  exact Finset.mem_insert_of_mem ha

theorem next_card (s : Prefix) :
    (next s).carrier.card = s.carrier.card + 1 := by
  exact Finset.card_insert_of_notMem (nextTerm_not_mem s)

/-- The full chain of actual finite prefixes, defined by natural
recursion from any certified initial prefix. -/
noncomputable def stages (s : Prefix) : ℕ → Prefix
  | 0 => s
  | n + 1 => next (stages s n)

theorem stages_carrier_mono (s : Prefix) :
    Monotone (fun n : ℕ => (stages s n).carrier) := by
  apply monotone_nat_of_le_succ
  intro n
  exact next_contains (stages s n)

theorem stages_ceiling_strict (s : Prefix) :
    StrictMono (fun n : ℕ => (stages s n).ceiling) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact next_ceiling_gt (stages s n)

theorem stages_card (s : Prefix) (n : ℕ) :
    (stages s n).carrier.card = s.carrier.card + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (next (stages s n)).carrier.card = s.carrier.card + (n+1)
      rw [next_card, ih]
      omega

/-- Each sequence term is the new actual element added on step n+1.
No anonymous collection or merely separately chosen residues. -/
noncomputable def sequence (s : Prefix) (n : ℕ) : ℕ :=
  (stages s (n+1)).ceiling

theorem sequence_mem (s : Prefix) (n : ℕ) :
    sequence s n ∈ (stages s (n+1)).carrier := by
  change (nextTerm (stages s n)) ∈
    (insert (nextTerm (stages s n)) (stages s n).carrier)
  exact Finset.mem_insert_self _ _

theorem sequence_strict (s : Prefix) :
    StrictMono (sequence s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact next_ceiling_gt (stages s (n+1))

theorem sequence_above (s : Prefix) (n : ℕ) :
    s.ceiling < sequence s n := by
  have hs := stages_ceiling_strict s (Nat.zero_lt_succ n)
  exact hs

/-- All pair sums of the actual infinite sequence, INCLUDING
f(i)+f(i), remain squarefree. -/
theorem sequence_pair_sums_squarefree (s : Prefix)
    (i j : ℕ) :
    Squarefree (sequence s i + sequence s j) := by
  let k : ℕ := max (i+1) (j+1)
  have hi : sequence s i ∈ (stages s k).carrier :=
    (stages_carrier_mono s (le_max_left _ _)) (sequence_mem s i)
  have hj : sequence s j ∈ (stages s k).carrier :=
    (stages_carrier_mono s (le_max_right _ _)) (sequence_mem s j)
  exact (stages s k).valid _ hi _ hj

/-- Every original seed element remains compatible with every
future sequence term, not just with a finite initial segment. -/
theorem seed_mixed_sums_squarefree (s : Prefix)
    {a : ℕ} (ha : a ∈ s.carrier) (n : ℕ) :
    Squarefree (a + sequence s n) := by
  have hseed : a ∈ (stages s (n+1)).carrier :=
    (stages_carrier_mono s (Nat.zero_le (n+1))) ha
  exact (stages s (n+1)).valid a hseed _ (sequence_mem s n)

/-- Strong uniform infinite extension theorem: EVERY nonempty
finite legal seed extends to an infinite strictly increasing sequence
above an arbitrary endpoint, and all old/new sums stay squarefree. -/
theorem exists_infinite_extension
    (F : Finset ℕ) (hF : SquarefreeSums F) (hne : F.Nonempty)
    (B : ℕ) (hB : F.max' hne ≤ B) :
    ∃ f : ℕ → ℕ,
      StrictMono f ∧
      (∀ n, B < f n) ∧
      (∀ i j, Squarefree (f i + f j)) ∧
      (∀ a ∈ F, ∀ n, Squarefree (a + f n)) := by
  let s : Prefix :=
    { carrier := F
      valid := hF
      nonempty' := hne
      ceiling := B
      ceiling_spec := by
        intro a ha
        exact (Finset.le_max' F a ha).trans hB }
  refine ⟨sequence s, sequence_strict s, ?_, ?_, ?_⟩
  · exact sequence_above s
  · exact sequence_pair_sums_squarefree s
  · intro a ha n
    exact seed_mixed_sums_squarefree s ha n

/-- The actual positive-integer infinite existence statement,
with all self-sums included, from the single legal seed {1}.
This existence direction was known; it is not the sharp open
growth-rate assertion of Erdős problem #1103. -/
theorem exists_infinite_squarefree_sum_sequence :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ n, 1 < f n) ∧
      (∀ i j, Squarefree (f i + f j)) := by
  have hone : SquarefreeSums ({1} : Finset ℕ) := by
    intro a ha b hb
    have ha' : a = 1 := by simpa using ha
    have hb' : b = 1 := by simpa using hb
    subst a
    subst b
    simpa using Nat.prime_two.squarefree
  obtain ⟨f,hmono,hpos,hsums,_⟩ :=
    exists_infinite_extension ({1} : Finset ℕ) hone
      (by simp) 1 (by simp)
  exact ⟨f,hmono,hpos,hsums⟩

#print axioms exists_larger_legal_term
#print axioms nextTerm_gt
#print axioms nextTerm_valid
#print axioms nextTerm_not_mem
#print axioms next_ceiling_gt
#print axioms next_contains
#print axioms next_card
#print axioms stages_carrier_mono
#print axioms stages_ceiling_strict
#print axioms stages_card
#print axioms sequence_mem
#print axioms sequence_strict
#print axioms sequence_above
#print axioms sequence_pair_sums_squarefree
#print axioms seed_mixed_sums_squarefree
#print axioms exists_infinite_extension
#print axioms exists_infinite_squarefree_sum_sequence

end Erdos1103.InfiniteConstruction
