# Erdős #1103: a coarse unconditional extension theorem in Lean

This is an **integration branch**, not a proof of the conjecture's
optimal infinite-sequence growth. The PR imports four previously
independently CI-certified modules by making verbatim byte-identical
copies under `Erdos1103/Research/`:

- finite prime-square CRT and exact Q-block supply (PRs #8/#10)
- all-prime squarefree-tail cutoff and finite count (PRs #12–#14)
- reciprocal-square sum plus all +1 rounding losses (PR #15)
- explicit quantitative window absorption (PR #16)

Their source copies are checked using `cmp` at the exact PR head
before Lean compiles the new theorem.

## Exact new theorem

For EVERY nonempty finite F⊂ℕ with all pair sums (including a=a)
squarefree, and every B≥max F, define

    K = |F|+1,
    P = {prime p : 2≤p≤16K},
    Q = ∏_{p∈P}p²,
    M = max F,
    n = 256 K²(B+M+Q+1).

Then there exists a natural t with

    B < t ≤ B+nQ
    SquarefreeSums (insert t F).

No extra CRT admissibility, squarefree-tail, density, or analytic
premises are used. The proof selects the residue of any old member
a₀∈F at each wheel prime (safe by *actual old pair sums*),
constructs n actual Q-spaced CRT candidates, and counts every
prime-square obstruction outside the wheel by the certified global
finite-sum bound. The reciprocal square bound plus an explicit
numeric choice of n forces strictly fewer than n failures.
The exact same survivor t satisfies diagonal and mixed constraints.

### Caution: this is not an improved state-of-the-art growth theorem

The bound is extremely coarse (Q grows very rapidly with |F|).
Iterating it gives an unconditional infinite extension procedure,
but a much weaker height sequence than the published
van Doorn–Tao construction a_j<exp(5j/log j). We do not claim
a breakthrough on Erdős #1103's optimal growth, nor novelty of
the underlying elementary sieve, nor completion of the written
near-1/5 short-window theorem.

## CI proof contract

Lean 4.35.0-rc2 and pinned Mathlib; exact-head
`lake build Erdos1103.Research.CoarseExtension`, warning-fatal
standalone recheck, two main theorem axiom audits, zero sorry,
only `propext`, `Classical.choice`, `Quot.sound`,
and exact byte-for-byte comparison of dependencies with their
already-certified research modules. Draft PR, no auto merge.
