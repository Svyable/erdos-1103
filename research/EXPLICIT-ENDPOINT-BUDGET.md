# Erdős #1103 — explicit endpoint budget

The two new Lean theorems are independent exact-arithmetic results.

Let K≥1, B,M,Q≥0, V=B+M+Q+1 and n=256K²V.
Whenever U≤2(B+(n+1)Q)+M, the main theorem proves

    K * (2n/(16K+1) + Nat.sqrt U) < n.

Its elementary certificate is U≤4nV=(32KV)², whence
Nat.sqrt U≤32KV. The reciprocal contribution is ≤n/8
and the sqrt rounding contribution is ≤n/8.

The companion theorem counts any subset of [2, Nat.sqrt U]
with at most Nat.sqrt U elements; no prime number theorem.

These statements feed PR #14's exact finite all-prime tail sum
and PR #15's Mathlib-backed reciprocal-square estimate.
They do **not** alone assert a legal extension: the still-required
Lean composition must construct locally legal wheel residues
and invoke certified PR #10's same-integer survival theorem.

Expected eventual extension bound is very coarse and height-
dependent; it does not resolve the optimal growth in Erdős #1103.
Zero sorry, standard axioms, exact-head warning-fatal CI required.
