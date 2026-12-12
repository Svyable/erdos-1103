# Erdős 1103 — scope: the gap to the next legal term

**Status: active research repository; the original #1103 problem remains open.**

**Research correction (December 12, 2026):** The absolute finite-extension
gap proposed below, depending **only** on `k=|F|` and not on `max F`, is
**false even for legal admissible singletons**. A *complete Lean proof*
of the CRT/Dirichlet obstruction constructs arbitrarily long gaps after
singleton prime seeds. Its exact unconditional theorem is
`Erdos1103.SingletonSquareTrap.no_uniform_singleton_gap`. See
[SingletonSquareTrap.md](research/SingletonSquareTrap.md) and its
Lean-certified fixed-residue infinite-family theorems. The separate
endpoint-dependent estimates in `research/SHORT-EXTENSION-WINDOWS.md` are
not refuted by this obstruction. The obsolete target is retained below
as historical context, not as an open conjecture to prove.

## The problem (verbatim, erdosproblems.com/1103)

> Let $A$ be an infinite sequence of integers such that every $n \in A+A$ is
> squarefree. How fast must $A$ grow?

Erdős notes there exists such a sequence which grows exponentially, but does not
expect such a sequence of polynomial growth.

**No formal-conjectures statement exists**: `1103.lean` is absent from
`google-deepmind/formal-conjectures` (the `ErdosProblems/` directory jumps
`1102.lean` → `1104.lean`). Any upstream Lean statement would have to be
written from scratch. (A separate finite extremal problem from §1.5 of
van Doorn–Tao — Tao's conjecture on $A(x)$ — has a claimed Lean proof by
Kenta Kitamura, but it does not solve 1103 itself.)

## What a "legal term" is

A finite set $F \subset \mathbb{N}$ is **legal** if every pairwise sum is
squarefree: $a + b$ squarefree for all $a, b \in F$ (including $a = b$).
Given a legal finite prefix $F$, a candidate $t \notin F$ is a **legal next
term** if $F \cup \{t\}$ is legal, i.e. $t + a$ is squarefree for every
$a \in F$ and $2t$ is squarefree.

**Extendability is exactly admissibility** (van Doorn–Tao notion): $F$ is
**admissible** if for every prime $p$ it avoids at least one residue class
mod $p^2$. If $F$ is admissible, then for each $p$ the forbidden residues
$\{-a \bmod p^2 : a \in F\}$ miss a class, so a legal $t$ exists prime by
prime; CRT + sieve make it simultaneous. If $F$ is not admissible, it can
be a dead end (no legal $t$ at all).

## Known bounds (not the target — do not re-chase these)

Finite problem: $ES_N$ = largest subset of $[N]$ with squarefree sums.
Konyagin (2004): $\log^2 N \log\log N \ll ES_N \ll
N^{11/15}\exp(O(\log N / \sqrt{\log\log N}))$.

Infinite problem, $A = \{a_1 < a_2 < \dots\}$ with squarefree sums:

| bound | source |
|---|---|
| $a_j \gg j^{15/11 - o(1)}$ (from $ES_N$ upper bound) | Konyagin, via van Doorn–Tao §1.3 |
| $a_j > 0.24\, j^{4/3}$ for all $j$ | erdosproblems.com/1103 summary of van Doorn–Tao (v2 paper text I read derives the $15/11$ form; the $4/3$ form is the site's summary — discrepancy flagged, not resolved) |
| $a_j < \exp(5j/\log j)$ for large $j$ (construction, squarefree terms) | van Doorn–Tao, arXiv:2512.01087 |
| $a_j \ll \exp(O(j^{1/2}/\log^{1/2} j))$ expected from modifying Konyagin | van Doorn–Tao §1.3 (remark, not proved there) |
| $\lvert A \cap [1,x]\rvert \gg (\log x)^2$, i.e. $a_j \le \exp(C\sqrt j)$ | **UNVERIFIED** proof claim by Xiyu Hu (July 2026, erdosproblems forum; arXiv "planned") — do not cite as a result |

Sven's direction: the asymptotic density is known; another density bound
won't win. The attack is the **gap**: how soon the next legal term appears.

## The gap target (the thing to prove)

**Finite Extension Lemma (obsolete, FALSE as stated).** There is an absolute constant
$C > 0$ such that for every finite admissible $F \subset \mathbb{N}$ with
$|F| = k$ and $m = \max F$, there is a legal next term $t$ with

$$m < t \le m + \exp(C\sqrt{k}).$$

Why this is the right target:
- It is local and finite — checkable, and formalizable as a statement about
  finite sets (see `Challenge.lean`).
- Summing the gaps gives $a_j \lesssim \exp(C'\sqrt j}$ for a sequence built
  by iterated extension — i.e. it would **reprove the Hu claimed bound**
  ($\lvert A\cap[1,x]\rvert \gg (\log x)^2$) and **beat the best published
  construction** $\exp(5j/\log j)$ of van Doorn–Tao. That is the win.
- It is strictly stronger than a density bound: it controls the waiting time
  at every step, not just the count.

## Proof route (written mathematics)

1. **CRT step (Lemma 1, formalizable now).** Fix $y = \sqrt k$ and
   $M = \prod_{p \le y} p^2$. Admissibility gives, for each $p \le y$, a
   residue class $r_p \bmod p^2$ avoided by all $\{-a : a \in F\}$.
   By CRT there is a class $r \bmod M$ such that every $t \equiv r \pmod M$
   has $t + a \not\equiv 0 \pmod{p^2}$ for all $p \le y$, $a \in F$.
   Cost: the class has density $1/M = \exp(-O(y)) = \exp(-O(\sqrt k))$.
   Mathlib has everything needed: `ZMod.chineseRemainder`, `Nat.Squarefree`.
2. **Sieve step (Lemma 2 — THE hard step).** Count $t \in (m, m+H]$,
   $t \equiv r \pmod M$, with $t + a$ squarefree for all $a \in F$, for
   primes $p > y$. Only $p \le \sqrt{2(m+H)}$ can divide any $t + a$.
   Each such $p$ forbids $\omega_p \le \min(k, p^2)$ classes mod $p^2$.
   Heuristic main term: $\frac{H}{M}\prod_{y < p \le \sqrt{2m}}
   (1 - \omega_p/p^2) \approx H \exp(-O(\sqrt k))$, since
   $\sum_{y<p} k/p^2 \approx k/y = \sqrt k$. So $H = \exp(C\sqrt k)$
   with $C$ large makes the count $\ge 1$. The rigorous version is a
   **quadratic Brun sieve** (Konyagin 2004) — a lower-bound sieve over
   prime squares with $k$ forbidden classes per prime, uniform in $k$ and
   in the residue pattern of $F$, in a short interval of an arithmetic
   progression. The error term must stay below the main term at
   $H = \exp(C\sqrt k)$; that uniformity is the whole difficulty.
3. **Assembly.** Lemma 1 + Lemma 2 give the extension; iterate to get the
   growth bound $a_j \lesssim \exp(C'\sqrt j)$.

## Verdict

- **Written mathematics: TRACTABLE.** Every ingredient exists in the
  literature (Konyagin's quadratic Brun sieve; van Doorn–Tao's
  admissibility/CRT machinery; Gallagher / van Doorn–Tao App. A large sieve
  for square moduli). No new idea is obviously needed — but the sieve
  uniformity (Lemma 2) is a serious analytic-number-theory argument, not a
  formality. First lemma to attack: Lemma 1 (CRT step) is easy; then the
  sieve count for a *fixed* $F$ before attempting uniformity in $k$.
- **Lean formalization: NOT YET.** Mathlib has a Selberg sieve
  (`Mathlib/NumberTheory/SelbergSieve.lean`, upper-bound oriented),
  `Nat.Squarefree`, and CRT — but no Brun lower-bound sieve for prime
  squares and no large sieve for square moduli. Formalizing Lemma 2 is a
  multi-month project on its own. The scaffold states the target and
  Lemma 1; Lemma 2 is the long pole.
- **Hardest step (named):** the uniform Brun-sieve lower bound — counting
  survivors $t$ in an interval of length $\exp(C\sqrt k)$ in a fixed CRT
  class, with $k$ forbidden residue classes mod $p^2$ at every prime
  $p > \sqrt k$, with error uniform in $k$ and in $F$'s residue pattern.

## Greedy sanity check (computed, not proved)

The naive greedy sequence (least legal next term at each step) runs
$1, 5, 21, 37, 41, 65, 73, 101, 137, 165, 181, 217, 281, 365, 381, \dots$
for the first 15 terms, gaps $\le 84$, $a_k / k^{4/3} \approx 10$ at $k=15$
(see `research/GreedyCheck.md`). Note: an early hand computation wrongly
gave $a_2 = 4$ — $8 = 2^3$ is divisible by $4$, hence not squarefree, so
$a_2 = 5$. The greedy's continuation is **unproven** (no theorem says it
never dead-ends), which is exactly why the gap bound is stated for
admissible prefixes, not for the greedy.

## Layout

- `Challenge.lean` — definitions (`SquarefreeSums`, `Admissible`,
  `LegalExtension`) + target theorem `finite_extension_gap` (sorry, TODO)
  + Lemma 1 (CRT step, sorry, TODO).
- `Solution.lean` — skeleton, mirrors Challenge.
- `research/FiniteExtensionLemma.md` — the plan above in more detail.
- `research/GreedyCheck.md` — the computation.

Toolchain: `leanprover/lean4:v4.35.0-rc2` (Palomar minimum). Not built
(no `lake build` run — Mathlib fetch/build is out of scope for a scaffold);
no GitHub repo, no PR.
