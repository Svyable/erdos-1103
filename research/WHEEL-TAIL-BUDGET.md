# Erdős #1103 — two-sided wheel supply and an exact squarefree tail budget

## Targeted unconditional finite theorem

Let P be a finite set of primes, Q the product of their squares, and
r(p) any prescribed class modulo p². For every endpoint B and number
of blocks n, the **same base residue** t₀ in (B,B+Q] produces n
distinct actual candidates

    tᵢ = t₀ + i Q   (0 ≤ i < n),

all lying in (B,B+nQ] and all realizing the required local classes.

The certified donor is PR #8's `finite_prime_square_crt_every_wheel_window`;
the proof retains the full Q and proves `wheel_progression_card` and
`wheel_progression_supply` by exact finite arithmetic.

## The tail-budget flip

Define `OutsideSquareBad F P t` to mean an ACTUAL prime p outside P
with p² dividing either 2t or t+a for some actual a∈F.

If F is already legal, r(p) satisfies BOTH local requirements
`2r(p)≠0` and `r(p)+a≠0`, and the number of bad members of
every compatible n-block CRT progression is **strictly less than n**,
then a real t∈(B,B+nQ] exists with `LegalExtension F t`.

The theorem
`legal_extension_of_outside_square_budget` proves the conditional
implication, with all hypotheses explicit and no analytic theorem
smuggled in. It handles diagonal sums t+t, actual old mixed sums t+a,
and exactly the same t in the tail and local conditions.

**NOT YET PROVED:** the actual uniform numerical bound
`#{bad indices}<n`. This is the named analytic flip. Bounding only
Euler-product density, or selecting one class independently at every
prime, does not discharge it. The count requirement is deliberately
*stronger* than mere local CRT compatibility.

## Verification

Standalone Lean source `research/FinitePrimeSquareCRT.lean`,
warning-as-error Lean 4.35.0-rc2, six named axiom audits, no custom
axioms or sorry, PR exact-head CI. Do not merge, claim priority, or
submit upstream as an Erdős #1103 solution. The original problem is open.
