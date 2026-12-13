# Erdős #1103 — automatic admissibility from squarefree diagonal sums

**Scope:** a complete, unconditional finite structural theorem in the original
Svyable/erdos-1103 predicates. This is **not** the analytic extension-window
lemma and **not** a solution of the infinite growth question.

## Exact mathematical result

Let F be any finite subset of natural numbers. Suppose every diagonal
sum a+a with a in F is squarefree. For every prime p, zero is an unoccupied
residue modulo p²: if a ≡ 0 (mod p²), then p² divides a+a, contradicting
squarefreeness. Consequently F is admissible under the repository's exact
definition: for every prime p there exists a residue class missed by F.

Therefore **every legal squarefree-sum finite prefix is automatically
admissible**, even without a nonemptiness or positivity hypothesis.

This is stronger than the original source scaffold's notion that
admissibility is an independent required assumption.

The same module proves a second local invariant: if F has all pairwise sums
squarefree and a,b ∈ F, then their residue classes modulo p² are **never
opposite**. Indeed a ≡ -b implies p² | a+b, contradiction. In particular
the occupied residues contain neither zero nor an opposite pair. If an
extension is actually legal, its enlarged prefix automatically remains
admissible; no extra preservation premise is necessary.

## Lean deliverables

File: `research/AutomaticAdmissibility.lean`

Exact existing definitions copied verbatim from `Challenge.lean` (not
imported because the original scaffold contains unrelated sorrys):

- `SquarefreeSums F := ∀ a ∈ F, ∀ b ∈ F, Squarefree (a+b)`
- `Admissible F := ∀ p, p.Prime → ∃ b : ZMod (p²), ∀ a ∈ F, (a : ZMod (p²)) ≠ b`
- `LegalExtension F t := t ∉ F ∧ SquarefreeSums (insert t F)`

Six independent named theorem audits:

1. `member_squarefree`
2. `diagonal_prime_square_nonzero`
3. `diagonal_implies_admissible`
4. `legal_implies_admissible`
5. `legal_no_opposite`
6. `extension_implies_admissible`

All squarefree claims include repeated summands.

## Certification

Pin: Lean 4.35.0-rc2, Mathlib at repository pin, warnings as errors.

```sh
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Data.ZMod.Basic
lake env lean -DwarningAsError=true research/AutomaticAdmissibility.lean
```

The dedicated GitHub workflow checks its **exact PR head SHA**, audits
six `#print axioms` reports against the standard whitelist
`propext`, `Classical.choice`, `Quot.sound`, and rejects `sorryAx`.

**Boundary:** no uniform next-term gap, positive density estimate, or
infinite growth rate is asserted by this finite lemma. The surviving
endpoint-dependent short-window research note remains written-only.

## Stacked theorem: quantitative fresh prime-square classes

The second (stacked) branch adds `forbiddenSquareClasses`, whose cardinality
is bounded by `2 * F.card + 1` **uniformly in the actual residue pattern**.
Thus for every odd prime p satisfying `2 * F.card + 1 < p ^ 2`, there is
a genuine class `x : ZMod (p ^ 2)` that avoids 0 and both `a` and
`-a` for each `a ∈ F`. The source-level theorem additionally proves
that `x+a ≠ 0` at p² for all old a and that inserting x increments the
occupied projection's cardinality by exactly one.

This is the **local, finite** half of the simultaneous-saturation rule.
It does **not** prove the analytic supply of actual integer x satisfying
the conditions simultaneously at all primes. A class at each prime is
not interchangeable with one integer in a short interval.

The three additional Lean theorems are:

- `forbiddenSquareClasses_card_le`
- `fresh_class_of_budget`
- `fresh_class_increases_projection`

The stacked exact-head CI audits **nine** named theorems including those
from the parent draft, with the same standard-axiom whitelist.

## Stacked frontier: all-prime local saturation (third draft)

This separate layer strengthens the simple F.card budget into the *actual*
occupied projection cardinality. Define
`R_p(F) := {a mod p² : a ∈ F}`. For any legal F and any prime p:

1. `legal_projection_card_bound`: `2*|R_p(F)| + 1 ≤ p²`,
   equivalently `|R_p(F)| ≤ (p²-1)/2`. Proof uses the certified
   no-zero/no-opposite geometry, injectivity of negation, and finite
   disjoint-union cardinalities. This holds at p=2 as well as odd p.
2. `fresh_residue_card_budget`: any finite residue set R with
   `2*|R|+1 < p²` has a missing class outside `{0}∪R∪(-R)`.
3. `local_saturation_choice`: for any nonempty legal F and **every**
   prime p, there exists one residue x modulo p² with x≠0 and
   x+a≠0 for every a∈F, such that
   `|R_p(F)∪{x}| = min(|R_p(F)|+1,(p²-1)/2)`.
   If the projection is saturated, choose an existing residue; if
   unsaturated, the strengthened projection budget supplies a fresh
   class. No p²>2*|F|+1 condition is needed.

All choices are for an actual legal source prefix, never synthetic
unrealizable forbidden arrays. **Quantifier boundary:** this theorem
proves local existence separately for every p, not one integer x that
simultaneously realizes the chosen classes for infinitely many primes.
The simultaneous short-window sieve and its large-square tail remain
unproved and are not premises of these new finite results.

The stacked exact-head CI audits 12 named Lean theorems, warnings fatal,
against the standard axiom whitelist. Keep parent drafts separate.
