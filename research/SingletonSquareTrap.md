# Erdős #1103 — the uniform singleton-extension-gap obstruction

**Status: COMPLETE LEAN REFUTATION of the overstrong uniform local lemma**,
not a solution or disproof of the original Erdős #1103. The indefinite
CRT family, prime-in-arithmetic-progression argument, admissibility,
and full extension-gap obstruction are all now formally proved in Lean
with standard axioms only. The *local lemma* proposed in the original
README and Challenge scaffold is false; the endpoint-dependent
research direction remains open.

## 1. Exact source, and the incorrect target

Erdős #1103 asks how slowly an infinite sequence A may grow when all
sums a+b (including a=b) are squarefree. Its published status is open.

This repository's original `README.md` / `Challenge.lean` proposed:

> There exists an absolute C such that every finite admissible legal F,
> with |F|=k and m=max(F), has a legal next term m<t<=m+exp(C sqrt(k)).

That claim is **FALSE**, even for k=1. It requires a gap bound depending
only on the *number of earlier terms*, uniformly over their magnitudes.
A separate research paper in this repository, `SHORT-EXTENSION-WINDOWS.md`,
instead proposes a gap of order exp(O(sqrt(k)))*(1+m^theta): our obstruction
does **not** refute that endpoint-dependent bound. Neither statement
settles the original existence/growth question for an infinite sequence.

We use the original source predicates verbatim in
`research/SingletonSquareTrap.lean`:

- `SquarefreeSums F := forall a in F, forall b in F, Squarefree (a+b)`.
- `Admissible F := forall p prime, exists b : ZMod(p^2), forall a in F,
   a != b`.
- `LegalExtension F t := t notin F and SquarefreeSums (insert t F)`.

The theorem `singleton_prime_admissible_legal` proves both hypotheses
for every odd prime singleton F={m}, using the squarefree repeated sum
2m and a genuinely unused residue class mod every prime square.

## 2. General obstruction (paper proof, classical CRT/Dirichlet)

Fix any positive integer K. Choose K distinct odd primes p_1,...,p_K,
all strictly larger than K. Put Q=prod_{i=1}^K p_i^2. By CRT, choose
r mod Q with

    r == -i (mod p_i^2)   for each i=1,...,K.

These are compatible congruences because the p_i are distinct; also
`gcd(r,Q)=1`, since every p_i > i. Dirichlet's theorem supplies
arbitrarily large primes m congruent to r mod Q. Take m>2. Then m is
odd, F={m} is legal and admissible (2m is squarefree).

For each t with m<t<=m+2K+1:

- If t is even, 4 divides 2t; hence the new repeated sum 2t is
  not squarefree.
- Otherwise t=m+2i, with 1<=i<=K. The prime square p_i^2 divides
  m+i and therefore divides m+t=2(m+i). The new mixed sum is not
  squarefree.

Thus for *every* K there are arbitrarily large legal admissible
singleton prime seeds whose next 2K+1 candidates all fail. Choosing K
above any proposed absolute e^C bound disproves the uniform
`exp(C sqrt(k))` finite-extension lemma at k=1. This is a classical
CRT/Dirichlet obstruction to an overstrong formulation, **not** a
claim of a new number-theory discovery or an Erdős #1103 resolution.

### What is fully proved in Lean (including the all-K construction)

`trap_forbids_all_next` proves the entire interval obstruction for every
K and every actual m satisfying `EvenShiftSquareTrap m K`.
`square_trap_of_modEq` proves the passage from an exact coprime modular
trap to every seed in its residue class.
`prime_gaps_from_residue_trap` applies Mathlib's **formalized Dirichlet
prime-in-AP theorem** to obtain arbitrarily large legal admissible prime
singletons with the full gap; no unproved analytic sieve is assumed.

`no_uniform_singleton_gap_of_crt_family` formalizes the exact implication

    (for every K there is a coprime residue trap)
       -> (for every fixed H, NOT UniformSingletonGap H).

The premise `for every K ...` is now **Lean-proved**, not written-only.
`prime_square_sub_coprime` proves that the new class `p²-(K+1)` is
coprime to `p²` for prime `p>K+1`. `extend_residue_square_trap` picks
`p>max(Q,K+1)`, uses Mathlib's `Nat.chineseRemainder` to preserve every
previous square obstruction, adds the new `(K+1)`-st obstruction, and
certifies coprimality of the resulting residue to the entire enlarged
modulus `Q*p²`. `all_residue_square_traps` closes this by induction
from `(r,Q)=(0,1)`. It is a genuine unbounded finite CRT *construction*,
not an assumption on an arbitrary assignment of local residues.

`no_uniform_singleton_gap` is the unconditional Lean theorem

    ∀ H : ℕ, ¬UniformSingletonGap H.

Even more explicitly, `arbitrarily_large_prime_gaps` proves:

    ∀ H B : ℕ, ∃ m>B, m prime, {m} legal and admissible,
       ∀ t, m<t≤m+H → ¬LegalExtension {m} t.

The proof is all kernel checked, including Dirichlet's theorem as a
Mathlib donor. No new analytic sieve estimate or custom axiom is used.

### Fully unconditional infinite prime families *in Lean*

Two concrete compatible CRT systems are kernel-checked:

- `r=241, Q=213444=11^2*3^2*2^2*7^2`, with K=4.
  Each prime m==241 (mod Q) has no legal extension in the next NINE
  positions. `arbitrarily_large_prime_nine_gaps` proves such primes exist
  past EVERY threshold B using formal Dirichlet.
- `r=2887, Q=509796=2^2*3^2*17^2*7^2`, with K=5.
  The factor `2^2` traps shifts 1 and 5 simultaneously.
  `arbitrarily_large_prime_eleven_gaps` proves arbitrarily large prime
  seeds have no legal extension in the next ELEVEN positions.

A compact independent fixture `m=47` has `47+1=48` divisible by 4,
`47+2=49` divisible by 7^2, `47+3=50` divisible by 5^2. The strict
interval `(47,54]` contains no legal next term, while t=55 is legal.
At m=241, `(241,250]` contains no legal extension; the checker finds
first nearby legal t=253. At m=2887, `(2887,2898]` has no legal
extension and the checker finds t=2899 legal. The finite witnesses are
real legal prefixes, not synthetic forbidden-residue assignments.

## 3. Correct replacement target / definition-first method

The failed route treated the next-term gap as a function solely of k.
Replace it with a **height-sensitive extension function**:

    G(F) = min{t-max(F) : t>max(F), LegalExtension F t}.

An endpoint-dependent upper bound such as
`G(F) <= exp(O(sqrt(k)))*(1+max(F)^theta)` is consistent with this
CRT obstruction. A constructive slow-growth theorem needs only one
well-chosen, recursively extendable family with controlled cumulative
gaps, not a bound valid for every legal singleton at every height.

The mathematical bottleneck now has a falsifiable shape: quantify how
large the CRT modulus/least representative must become to force a gap
of length H, and couple that endpoint height to the proposed sieve
window. The CRT obstruction **does not refute** a bound that depends
on max(F), nor does it refute growth bounds along a carefully chosen
infinite admissible sequence.

## 4. Certification and boundaries

Pinned toolchain `leanprover/lean4:v4.35.0-rc2`, repo Mathlib dependency
at `v4.35.0-rc2`. The following all run with warnings fatal:

    lake env lean -DwarningAsError=true research/SingletonSquareTrap.lean
    python3 research/check_singleton_squaretrap.py
    python3 -O research/check_singleton_squaretrap.py

All new `#print axioms` reports must contain only
`propext`, `Classical.choice`, `Quot.sound`, with zero `sorryAx`.
The original scaffold's sorry-marked claims remain separate and are NOT
used or built as premises. This draft is a fully certified counterexample
to an auxiliary research statement, **not** a conjecture-solving PR. The dedicated head-pinned GitHub workflow
checks this research module and both checker modes. No upstream/Palomar
submission or mathematical priority claim.
