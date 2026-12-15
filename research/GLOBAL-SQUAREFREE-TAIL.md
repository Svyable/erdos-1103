# Erdős #1103 — exact global squarefree-tail cutoff

## Mathematical target

Build on the **certified** one-outside-prime diagonal + mixed
obstruction bound in PR #13.

For any legal seed F (legality is not even needed for this counting
part), prime-square wheel P including 2, its product Q, and positive
t₀, consider `t_i=t₀+iQ` for `0≤i<n`. If every a∈F is at most M,
and `U≥2(t₀+nQ)+M`, then **every** outside prime p that blocks
some actual candidate satisfies

    2≤p≤floor(sqrt U).

Thus the infinite-looking outside-prime existential is an ordinary
finite union. It follows rigorously, with no density or independence
heuristics, that

    #{i<n : ∃prime p∉P, p² | (2t_i)
       OR ∃a∈F, p² | (t_i+a)}
      ≤ Σ_{p∈R(P,U)} (|F|+1) (floor(n/p²)+1),

where `R(P,U) = { p prime : p∉P, 2≤p≤Nat.sqrt U }`.

The count includes repeated diagonal sums, original mixed sums,
every actual candidate, and the same endpoint throughout.

## Lean names

The new module contents appended to
`research/PrimeSquareProgression.lean` contain five theorem
statements and two auxiliary definitions:

- `finite_outside_prime_family_hits_le`
- `outsidePrimesUpTo_prime`
- `outside_square_obstruction_has_cutoff`
- `outside_tail_reduces_to_finite_cutoff`
- `outside_square_tail_global_finite_bound`

They extend the seven certified declarations from PR #13.
The entire module is checked on the PR's immutable head with Lean
4.35.0-rc2, warning fatal, exactly 12 named axiom audits, no
`sorryAx`, and only standard axioms.

## Exact remaining flip

The global finite aggregation **alone does not guarantee a survivor**.
We still need an explicit sufficiently strong estimate on

    Σ_{y<p≤sqrt U} floor(n/p²) + #{y<p≤sqrt U}

and a choice of n that makes (k+1) times this expression strictly
less than n, with U growing as 2(B+nQ)+M.

A candidate elementary numerical bound (not certified in this PR) is

    Σ (floor(n/p²)+1) ≤ n/y + sqrt U

when P contains every prime ≤ y, derived by an ordinary reciprocal
square tail and a trivial count of potential primes. Its rigorous
finite-series inequality and explicit n-selection are the next
Lean tasks. PR #10 already formalizes the final implication
`#bad<n → LegalExtension F t`.

Only a coarse endpoint-dependent extension estimate would follow;
the much stronger near-1/5 analytic short-window theorem and the
optimal infinite growth of Erdős #1103 remain open.
