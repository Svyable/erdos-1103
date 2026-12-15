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
