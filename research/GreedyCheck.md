# Greedy sanity check (computed 2026-12-07)

The naive greedy sequence — at each step take the least $t$ greater than the
last term with $t + a$ squarefree for all previous $a$ and $2t$ squarefree —
begins:

$$1,\ 5,\ 21,\ 37,\ 41,\ 65,\ 73,\ 101,\ 137,\ 165,\ 181,\ 217,\ 281,\ 365,\ 381,\ \dots$$

First 15 terms, gaps: 1, 4, 16, 16, 4, 24, 8, 28, 36, 28, 16, 36, 64, 84, 16
(max gap 84). $a_k / k^{4/3} \approx 10.3$ at $k = 15$ and growing slowly —
consistent with (but far above) the lower bound $a_j > 0.24\,j^{4/3}$.

## Correction to a hand computation

An early hand computation wrongly gave $a_2 = 4$: $t = 4$ has $4 + 1 = 5$
squarefree, but $2t = 8 = 2^3$ is divisible by $4 = 2^2$, hence NOT
squarefree. So $a_2 = 5$. All values above were verified by brute force
(sympy `mobius` squarefree test, search window up to 200,000 for the
first 15 terms). Do not trust hand squarefree checks on powers of 2.

## Why the greedy is not the target

The greedy's continuation is unproven — there is no theorem saying it never
dead-ends. (A finite legal set can in principle be a dead end if for some
$p$ the residues $\{-a \bmod p^2\}$ cover all classes; admissibility is the
condition that rules this out, and the greedy is not known to preserve it.)
Hence the gap bound in the README is stated for admissible prefixes, not
for the greedy sequence. The greedy data above is evidence that small gaps
are typical early on, nothing more.
