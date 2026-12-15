# Erdős #1103 — finite prime-square CRT with explicit wheel height

**Scope:** unconditional finite modular alignment, independent of the
infinite analytic squarefree tail. This branch is stacked on the
already-certified automatic-admissibility PR #5 and does not import
the old sorry-marked `Challenge.lean`.

## Exact theorem

For a finite set of primes `P`, an arbitrary **dependent** choice
`r(p) : ZMod(p²)` for every natural p, and any threshold B, set

    Q(P) = ∏_{p∈P} p².

Then one can select an actual natural number t such that

    B < t ≤ Q(P)*(B+2)
    ∀ p ∈ P, (t : ZMod(p²)) = r(p).

The result is independent of the size of P and retains the entire
CRT modulus Q(P), so it does **not** contradict PR #3's negative
singleton-gap theorem. It is not a cardinality-only short-window result.

## Proof mechanism

- Distinct primes have coprime squares, with exact
  `Set.Pairwise` evidence from `Nat.coprime_primes`.
- Mathlib's `Nat.chineseRemainderOfFinset` constructs a residue
  `c < Q` satisfying all prescribed prime-square congruences.
- Set `t=c+Q*(B+1)`. Then `B<t≤Q*(B+2)`.
- Transfer `Nat.ModEq` to equality in each `ZMod(p²)`
  using `ZMod.natCast_eq_natCast_iff` and
  `ZMod.natCast_zmod_val`.

## Quantifier boundary

The theorem is **finite P**. Once PR #7 certifies
`local_saturation_choice`, it will supply a nonempty permitted
class at each p; this CRT theorem will glue *finitely many* such
classes into one actual integer above the seed endpoint.

What is still missing is the analytic uniform count of candidates
avoiding all prime-square constraints **outside the chosen wheel**.
A separate class for each prime is not yet one globally valid extension.

## Verification contract

File `research/FinitePrimeSquareCRT.lean`, pinned Lean
`v4.35.0-rc2` / Mathlib, warning-fatal standalone compilation,
two named `#print axioms`, only `propext`,
`Classical.choice`, `Quot.sound`, no sorry/custom axioms,
dedicated exact-head CI. Draft PR only; no upstream/Palomar.

## Stronger final form: every wheel-length interval

The exact finite-CRT representative can be reduced modulo the wheel
without losing its prescribed prime-square classes. Consequently,
the new theorem `finite_prime_square_crt_every_wheel_window` proves:

    Q(P)=∏_{p∈P}p²,
    ∀ B, ∃ t, B<t≤B+Q(P),
      ∀p∈P, (t : ZMod(p²))=r(p).

This is **strictly stronger** than the earlier bound
`t≤Q(P)*(B+2)`: there is a compatible integer in **every**
consecutive interval of length Q(P), independent of endpoint B.

The proof first obtains an actual CRT integer t>B, sets
`d=t-(B+1)`, and takes `t'=B+1+(d % Q)`.
Because `d % Q<Q`, the new integer lies in `(B,B+Q]`.
The identity `d % Q ≡ d (mod Q)` transfers all exact
prime-square conditions from t to t'.

This still concerns **only the finite wheel**. The global
squarefree tail (all primes not in P) remains unproved. The
new theorem adds one more standard-axiom audit, for a total of 3.
