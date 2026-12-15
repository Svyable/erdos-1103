# Erdős #1103 — genuine infinite Lean construction from the coarse extension

This branch integrates the **already independently merged and green**
`Erdos1103.CoarseExtension.unconditional_coarse_extension` into
an actual infinite increasing sequence. It does not assume an
analytic short-window sieve or prime-square local classes independent
of actual integer candidates.

## Full formal statement
For EVERY nonempty finite seed F with diagonal-inclusive squarefree
pair sums, and EVERY B≥max(F), one can construct an actual function

  f : ℕ → ℕ

such that

* `StrictMono f`;
* `B < f n` for all n;
* `Squarefree (f i + f j)` for all i and j, **including i=j**;
* `Squarefree (a + f n)` for every old a∈F and n.

The initial seed `{1}` yields the familiar existence theorem for
a genuine infinite strictly increasing sequence of positive integers
whose pairwise sums are squarefree.

## Proof
`Prefix` stores an actual finite set, its genuine squarefree-sums
theorem, nonemptiness, and an upper endpoint. Each successor uses
the `CoarseExtension` witness strictly beyond that endpoint,
inserts it into the actual set, preserves legality and strictly
raises the endpoint. The cardinality increases **exactly one** on
every step. Natural recursion gives an infinite chain of nested
actual finite legal sets, and each generated term is a member of
its successor prefix. Comparing arbitrary indices inside a common
future prefix proves all pair sums squarefree.

## Novelty and scope
The existence of infinite sets with squarefree pairwise sums is
known, and published van Doorn–Tao constructions grow much more
slowly than our resulting explicit coarse recurrence. The theorem is
a Lean formalization and closure of an existing finite result,
**not a mathematical solution of the sharp open growth question**.

The genuinely open next target is to sharpen the endpoint-dependent
extension step far below the full prime-square wheel Q or prove
new universal growth lower bounds. The written near-1/5
short-window analysis is not imported.

## Verification contract
Lean pinned to v4.35.0-rc2, exact-head GitHub CI, warning-as-error
standalone recheck, 17 named `#print axioms` all within standard
`propext`, `Classical.choice`, `Quot.sound`, zero sorry, and
byte-identical source proof dependencies.
Keep draft until green; no Palomar/FC submission by default.
