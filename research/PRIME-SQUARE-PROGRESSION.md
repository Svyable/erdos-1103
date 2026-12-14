# Erdős #1103 — affine prime-square obstruction count

**Target:** certify the one-prime arithmetic-progression count needed
for the positive squarefree tail bound, stacked on exact-head green
PR #10. This is a reusable finite combinatorial theorem, **not** a
claim of a new general sieve theorem or a resolution of #1103.

For any modulus m>0, any slope c coprime to m, affine offset a,
and any n≥0:

    # {i<n : m | c*i + a} ≤ floor(n/m) + 1.

In fact every two hits satisfy i≡j (mod m); this is derived by
cancelling c in a modular congruence using gcd(c,m)=1, not by
assuming independent residue labels. The upper bound is proved
using Mathlib's **exact** `Nat.count_modEq_card` formula, so the
rounding +1 is explicit.

For any finite family A of affine shifts, the corresponding union
of hits has cardinality ≤ |A|*(floor(n/m)+1). This follows by
literal finite union and does not presume the shifts are disjoint.

Application: if p is prime and p does not divide the CRT wheel
modulus Q, each actual mixed sum t0+iQ+a with p² as square
divisor contributes at most floor(n/p²)+1 candidate indices.
This is independent of any analytic prime counting theorem.

**Remaining:** sum over the actual outside prime squares with
p² ≤ 2(B+nQ)+max F, and separately handle the diagonal 2t,
which requires p≠2 and coprimality of 2Q to p². Combine with
the already certified legal-extension transfer in PR #10.

## Exact verification
Lean v4.35.0-rc2, Mathlib pinned in repo. Warning fatal,
standalone file `research/PrimeSquareProgression.lean`,
four named `#print axioms`, standard axioms only, no sorry.
CI checks exactly the PR head, with independent Python integer
tests in normal and optimized mode. Keep draft, no merge or
Palomar/FC submission.
