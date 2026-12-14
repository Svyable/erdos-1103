# Erdős #1103 — exact reciprocal-square tail against CRT progression

The certified all-prime finite aggregation in PR #14 reduces the
positive extension problem to a sum of ordinary integer floors and
one rounding term per prime:

    Σ_{p outside wheel, p²≤U} (k+1)(floor(n/p²)+1).

The theorem file `research/ReciprocalSquareTail.lean` gives
an unconditional and mathematically general upper bound for
**arbitrary finite sets of integers R in (y,U]**, not just primes:

    Σ_{p∈R} 1/p² ≤ 2/(y+1)

    Σ_{p∈R} floor(n/p²)
       ≤ 2n/(y+1)             (interpreted in ℝ)

    Σ_{p∈R} (k+1)(floor(n/p²)+1)
       ≤ (k+1)[2n/(y+1)+|R|].

The reciprocal result is imported from the *proved* Mathlib
`sum_Ioo_inv_sq_le` lemma and combined with `Nat.cast_div_le`,
so there is no infinite-series theorem being assumed and no
discarded +1 rounding loss.

**Still required for the original #1103 positive frontier:**
bound |R| by Nat.sqrt(U), choose y≥8(k+1), and prove an explicit
sufficiently large n makes
`(k+1)(2n/(y+1)+sqrt U) < n`
with U growing as `2(B+(n+1)Q)+max F`.
Then combine with PR #14's finite tail bound and the exact legal
extension transfer of PR #10. The result would be a coarse
unconditional endpoint-dependent extension, not the near-1/5
short-window theorem or the unknown optimal growth.

This remains separate from the negative saturated-shape CRT
obstruction (PR #11), which is fully certified.

Lean 4.35.0-rc2, warning-fatal, exact-head, three
`#print axioms` reports with the usual standard axioms whitelist,
zero sorry. Retain draft until CI exit 0.
