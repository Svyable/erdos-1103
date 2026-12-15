# Erdős #1103 — saturated-shape gaps survive prime rescaling

**Exact structural goal.** Let F be any finite nonempty legal set of
positive natural numbers, with every diagonal and off-diagonal sum
squarefree, and assume all its odd-prime projections are saturated:

    |F mod p²| = min(|F|,(p²-1)/2)  for every odd prime p.

For every gap length H and threshold B there is an arbitrarily large
prime q>B so that qF is legal, has the same cardinality, is still
saturated at **every odd prime**, and has no legal extension among
(q·max F, q·max F+H].

This adds a genuine saturation invariant to the all-shape gap
obstruction already certified in PR #9. It does not solve #1103 or
disprove the surviving endpoint-dependent short-window theorem.

**Two mathematical cases for projection preservation.**

- If p≠q, multiplication by q is a unit modulo p². Hence
  |qF mod p²|=|F mod p²| exactly.
- At p=q, multiplication by q is NOT a unit modulo q². Instead
  q>2 max F ensures the maps a↦a mod q² and a↦qa mod q² are
  both injective on F: the second claim follows by cancelling q
  from a congruence modulo q² and using a,b<q.
  Thus both projections have cardinality |F|, and original
  saturation at q supplies the necessary min-bound.

**Source-level Lean gates** (full theorem declarations, not aliases):

- `prime_scale_projection_card_ne`
- `prime_scale_projection_card_at_self`
- `prime_scale_preserves_saturation`
- `cofinally_long_gaps_for_saturated_shapes`

Stack directly on the exact audited head of PR #9. CI must compile
the 32 named theorems with warnings as errors and show only
`propext`, `Classical.choice`, `Quot.sound`. No sorry or custom
axioms. The stronger result is a finite local counterexample, not
a global infinite-sequence construction.
