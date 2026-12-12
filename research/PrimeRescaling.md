# Erdős #1103 — exact constructive extensions and the surviving squarefree tail

**Status:** [Lean] unconditional finite constructions and exact same-prefix
local/tail reduction; [computational] independent positive/falsifier/boundary
controls. **Original Erdős #1103 is NOT solved.** Do not merge this
research draft or submit to Palomar/upstream as a conjecture solution.

## 1. Pinned source and the actual question

Base `Svyable/erdos-1103` main:
`2a06962745ac56e6670a9d9cfbad30100dabfa13`. Source definitions
from `Challenge.lean` are duplicated **verbatim** inside the new
sorry-free module, so proofs do not depend on the old scaffold's
sorry-marked statements:

    SquarefreeSums F := for all a,b in F, Squarefree(a+b)
    LegalExtension F t := t not in F and SquarefreeSums(insert t F)

Repeated sums `a+a` are mandatory. No assumption of admissibility or
unproved sieve theorem enters these finite results. The original
problem concerns an **infinite** sequence with all pair sums squarefree
and the best possible rate of growth, not the feasibility of one
finite extension. In draft PR #3 (`fe822645f40aef6ea67326b7816d48f45492a343`),
the overstrong, endpoint-independent local extension-gap lemma is
refuted for arbitrarily large *prime singletons*. That is a separate
fully certified negative result. The present PR attacks the **positive**
height-sensitive mechanism, without inheriting any original-conjecture
proof status from PR #3.

## 2. Explicit positive constructions [Lean-certified]

### Exact prime rescaling criterion

For *any* finite legal set F and prime p, with `p • F` denoting
`{p*a : a in F}`,

    SquarefreeSums(p • F)
      IFF for all a,b in F, p does NOT divide a+b.

`prime_scale_iff` proves both implications with the actual Mathlib
`Nat.squarefree_mul_iff`: multiplying a squarefree sum by a prime
remains squarefree iff the prime is coprime to that sum. This is a
complete criterion, not a heuristic product budget. `prime_scale_legal`
proves the simpler sufficient condition `p > max_{a,b in F}(a+b)`.
`cofinally_large_legal_prime_scalings` uses Euclid's infinitude of
primes to produce **arbitrarily high legal finite patterns** from
any fixed nonempty positive legal F. `legal_triple_base` certifies the
specific three-term pattern `{1,5,21}` with pair sums
`2,6,10,22,26,42`; `cofinally_large_legal_triples` then proves
arbitrarily high prime-scaled legal triples `{p,5p,21p}` exist.
It does not construct an infinite nested chain — the scaled
configurations do not contain their donors.

### The fivefold singleton extension and its sharpness

For every prime `m>10`,

    LegalExtension {m} (5*m),    m < 5*m <= m + 4*m.

The three relevant sums are `2*m`, `6*m`, and `10*m`. Each is
squarefree because m is prime and greater than every prime factor of
2,6,10. `prime_fivefold_extension` and
`prime_singleton_linear_extension` certify these exact facts.

The coefficient 5 is optimal *among integer scalar multipliers*:
`low_scalar_impossible` proves no `c*m` is a legal next term for
`c=1,2,3,4` and any positive m. `fivefold_first_valid_scalar`
combines this with the successful c=5 case for primes m>10.
This does NOT assert that the earliest legal **integer** term is 5m;
e.g. at m=47 the actual next term is 55, much smaller than 5m=235.

The explicit positive bound `gap <= 4*m` is **compatible** with PR #3's
proof that there is no bound depending only on the singleton size k=1:
a proportional-to-height bound may grow arbitrarily large as m grows.

## 3. Constructive finite sieve interface [Lean-certified]

Every legal finite F lies in **one odd residue class modulo 4**:
`legal_member_odd`, `legal_one_mod_four_class`, and
`extension_mod_four_locked`. A successful new t must occupy exactly
the original class, because mixing 1 and 3 creates an even sum
divisible by 4.

For a *fixed finite wheel* Q and candidate t, define

    LocallySquarefreeAt F Q t :=
      for all primes p with p^2 | Q,
        p^2 does not divide 2*t or any t+a (a in F).

For any nonempty legal F and any a0 in F, every t congruent to a0
modulo Q is locally safe. `safe_residue_of_legal_prefix` proves this
because 2a0 and a0+a are squarefree for all old a. **All local
congruences are synchronized by one actual residue**, with no arbitrary
or independent prime-label assignment. For any Q>0,
`local_wheel_candidate` explicitly constructs

    t = a0 + Q*(max(F)+1),
    max(F) < t <= max(F)+Q*(max(F)+1),

satisfying every small-prime-square exclusion. Further,
`unbounded_local_wheel_candidates` proves such locally safe integers
exist above any B at the same fixed F and Q.

### Exact missing implication: the tail

Define `TailSquarefreeAt F Q t` by the **same exclusions** at primes p
with `p^2` **not** dividing Q. For F already legal and t>max F,

    LegalExtension F t
       IFF LocallySquarefreeAt F Q t AND TailSquarefreeAt F Q t.

This is kernel-certified as `extension_iff_local_and_tail`.
`unbounded_extensions_iff_tail_supply` upgrades it to the exact
`forall B exists t>max(B,max F)` quantifier, keeping F and t the SAME
in both components. No independent-minimum or prime-only surrogate
is substituted.

**Sharp falsifier:** F={1}, Q=4, t=9 passes all finite-wheel square
checks, since t=1 mod4; nevertheless the new self-sum is 2t=18,
which has 3^2 as a divisor. `local_without_tail_falsifier` proves
this *genuine* source-level failure in Lean, not just computationally.
Hence “CRT-compatible residue ⇒ true extension” is **false** without
the large-prime-square tail.

## 4. New tractable analytic target [WRITTEN ONLY]

Find a **positive supply of tail-clear candidates** in the explicit
safe residue class `t ≡ a0 (mod Q)`, for suitable growing Q, uniformly
over a controlled family of legal finite prefixes. In Lean this is the
right-to-left side of `unbounded_extensions_iff_tail_supply`.

For one singleton this resembles the elementary two-shift squarefree
sieve on the single parity class `t ≡ a0 (mod 4)`. For arbitrary k,
the quadratic sieve must count survivors of *all* k+1 shifts,
including the repeated term 2t, with an error controlled by the
actual endpoint height and CRT modulus. PR #3 proves that no choice
of the cutoff can give a next-term gap depending **only** on k for
every legal prefix, so any uniform theorem must expose a height
parameter, restrict to well-chosen seeds, or target an infinite
nested construction directly.

The formal reduction here is exact but **does not prove that tail-clear
candidates always exist**, does not turn finite non-nested scalings
into an infinite sequence, and does not settle the original growth
rate. The counterexample F={1},Q=4,t=9 prevents conflating the two.

## 5. Verification [reproducible]

Pinned Lean `v4.35.0-rc2`, Mathlib at repository `v4.35.0-rc2`.

    lake env lean -DwarningAsError=true research/PrimeRescaling.lean
    python3 research/check_prime_rescaling.py
    python3 -O research/check_prime_rescaling.py

All **21** named `#print axioms` reports use only standard
`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`, `admit`, or
custom axioms occur in this research module. No claim of no-sorry in
the unchanged root `Challenge.lean`, which still carries an obsolete
sorry-marked scaffold pending independent cleanup.

The independent checker verifies: 265 prime-scaling iff examples;
74 prime-singleton fivefold extensions and failures at coefficients
1..4; 128 finite-wheel height instances; 6400 exact local/tail
extension equivalences; mod4 locking and the F={1},Q=4,t=9
falsifier. All assertions use explicit `ValueError` controls and pass
with or without Python optimizations. Head-pinned GitHub CI repeats
these checks and audits every named theorem at the **exact PR SHA**.
Local success is not a claim that remote CI is green.
