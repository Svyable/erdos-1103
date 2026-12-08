# Finite Extension Lemma — detailed plan

Target: there is an absolute constant $C > 0$ such that every finite
admissible $F \subset \mathbb{N}$ with $|F| = k$ and $m = \max F$ has a legal
next term $t$ with $m < t \le m + \exp(C\sqrt k)$.

## Why the heuristic gives $\exp(C\sqrt k)$

Fix $y = \sqrt k$, $M = \prod_{p \le y} p^2$, so $M = \exp((2+o(1))y)$.
After the CRT step, candidates $t$ live in one class mod $M$ (density $1/M$).
For $p > y$, each prime forbids $\omega_p \le \min(k, p^2)$ residue classes
mod $p^2$; only $p \le \sqrt{2(m+H)}$ matter (beyond that, $t + a < p^2$,
so $p^2 \mid t+a$ is impossible). The surviving density is roughly

$$\frac{1}{M}\prod_{y < p \le \sqrt{2m}} \Bigl(1 - \frac{\omega_p}{p^2}\Bigr)
\approx \exp(-O(y)) \cdot \exp\Bigl(-k\sum_{p>y} \frac{1}{p^2}\Bigr)
\approx \exp(-O(\sqrt k)) \cdot \exp(-k/y) = \exp(-O(\sqrt k)),$$

using $\sum_{p > y} 1/p^2 \approx 1/y$ and $k/y = \sqrt k$. Hence a window
$H = \exp(C\sqrt k)$ with $C$ large contains $\approx H \exp(-O(\sqrt k))
\ge 1$ legal candidate. The rigorous version of "roughly" is the quadratic
Brun sieve; the error term is the hard step.

## Step 0 — extendability = admissibility (easy, do first)

Prove: $F$ finite is extendable (some legal $t$ exists) iff $F$ is admissible.
($\Rightarrow$: if some $p$ has $\{-a \bmod p^2\}$ covering all classes, every
$t$ is blocked at $p$. $\Leftarrow$: CRT over $p \le \sqrt{2m}$ gives a class
dodging every prime at once — but note this naive CRT has modulus
$\prod_{p \le \sqrt{2m}} p^2$, astronomically larger than $\exp(C\sqrt k)$;
it proves existence, not the gap bound. The gap bound needs the sieve to
handle large primes instead of CRT.)

## Step 1 — CRT step (Lemma 1 in Challenge.lean)

Only small primes $p \le y = \sqrt k$ go through CRT. Admissibility gives a
spare class at each $p$; CRT combines them into one class mod $M$.
Formalizable in Lean now (`ZMod.chineseRemainder`).

## Step 2 — sieve count (Lemma 2, the hard step)

Count $N(H) = \#\{t \in (m, m+H] : t \equiv r \pmod M,\ t + a$
squarefree $\forall a \in F\}$. Need a lower bound $N(H) \ge 1$ for
$H = \exp(C\sqrt k)$. Tools: Konyagin's quadratic Brun sieve (2004) for the
finite problem; Gallagher / van Doorn–Tao Appendix A large sieve for square
moduli to control the error term. The uniformity in $k$ and in $F$'s residue
pattern is the whole difficulty — the sieve dimension grows with $k$
($\omega_p$ up to $k$ classes per prime), so off-the-shelf Brun does not
apply verbatim; Konyagin's version is the one built for exactly this.

Attack order: (a) prove the count for a *fixed* $F$ and *fixed* $k$ with
$H$ allowed to depend on $F$ (soft version, mainly bookkeeping);
(b) make $H$ depend only on $k$ via uniform error control;
(c) optimize the constant to get the clean $\exp(C\sqrt k)$ form.

## Step 3 — assembly and inversion

Iterate the extension lemma from $F_0 = \{1\}$ (check: $1$ is admissible and
legal since $2$ is squarefree) to build $A = \{a_1 < a_2 < \dots\}$ with
$a_{j+1} - a_j \le \exp(C\sqrt j)$, hence $a_j \lesssim \exp(C'\sqrt j)$.
This beats van Doorn–Tao's $\exp(5j/\log j)$ and matches the scale of Hu's
unverified $(\log x)^2$ claim.

## What NOT to do

- Do not chase another density bound ($|A \cap [1,x]|$ asymptotics) — Sven
  ruled it out; the gap bound subsumes the density improvement anyway.
- Do not target the greedy sequence: its continuation is unproven, and the
  gap bound is about admissible prefixes, not greedy ones.
- Do not claim Hu's $(\log x)^2$ bound as a result — it is an unverified
  forum claim (July 2026, arXiv "planned").
