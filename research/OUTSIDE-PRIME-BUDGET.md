# Erdős #1103 — complete one-outside-prime squarefree-sum budget

This branch stacks on exact-head certified PR #12. It closes the
local, per-prime step needed to replace PR #10's raw tail-bad predicate
with an explicit finite upper bound.

## Source theorem

Let P be any finite set of primes containing 2. Write

    Q = ∏_{q∈P} q².

For **every prime p outside P**, every finite seed F (legal or not),
every starting candidate t₀, and every index count n:

    #{ 0 ≤ i < n :
        p² | 2(t₀+iQ)
        OR (∃a∈F, p² | t₀+iQ+a) }
        ≤ (|F|+1) * (floor(n/p²)+1).

The proof derives `p∤Q` from the ACTUAL product of prime-square
wheel moduli. Since P contains 2, p≠2; hence both Q and 2Q are
invertible modulo p².

- `outside_prime_not_dvd_wheel` — excludes a prime factor
  outside the wheel, using prime-divides-product and distinct primes.
- `prime_square_diagonal_hits_le` — counts the *new diagonal*
  using the affine slope 2Q, rather than silently omitting 2t.
- `outside_prime_all_sum_hits_le` — a literal union bound for
  1 diagonal and |F| actual mixed shifts, retaining the +1
  rounding term for each.

The theorem is uniform in the residue arrangement of F. It
does not use a sieve or probabilistic independence.

## Remaining analytic task

The strict outside-prime bad-count condition in PR #10 follows
from summing the per-prime upper bounds over all p outside P
with p² ≤ 2(B+nQ)+max(F). To turn that finite sum into an
unconditional useful n, one must formalize the sum's arithmetic
upper bound and choose a cutoff. The elementary target is

    (|F|+1) * (n/y + sqrt(2(B+nQ)+max F)) < n

for P containing every p≤y, with y≫|F|.
This branch does **not** claim that last inequality has been
formalized or that the near-1/5 short-window sieve has been proved.

## Certification

Lean 4.35.0-rc2 pinned Mathlib, source
`research/PrimeSquareProgression.lean`, warning-as-error exact-head
CI, seven named `#print axioms` under permitted
`propext`, `Classical.choice`, `Quot.sound`, zero sorry;
independent arithmetic controls in normal and optimized Python.
Maintain a draft PR; no automatic merge or Palomar submission.
