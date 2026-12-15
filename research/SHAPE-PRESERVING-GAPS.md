# Erdős #1103 — arbitrarily long extension gaps for every finite legal shape

**Status:** a stronger all-cardinality CRT/Dirichlet research theorem.
This is a local finite-extension obstruction, **not** a solution to the
original infinite growth problem. Exact Lean kernel/CI status must be
read from the stacked draft PR; there is no analytic squarefree-window
theorem in this branch.

## The theorem (all shapes, all H)

Fix **any** finite nonempty set F of *positive* natural numbers such that
every sum a+b, **including a=a**, is squarefree. Write M=max F.
For every H and B there exists a prime q>B, arbitrarily large, such that

- qF = {qa : a∈F} is a legal finite set;
- |qF|=|F| and max(qF)=qM;
- **no** t with qM<t≤qM+H extends qF legally.

In fact for every j=1,...,H one can force a prime square p_j² to
divide qM+(qM+j) = 2Mq+j; this is a real mixed-sum obstruction
at the **same actual endpoint**, not an independently chosen candidate.

This strengthens PR #3, which established arbitrarily long gaps only
for prime singleton seeds. It shows that a cardinality-only extension
bound cannot be recovered merely by restricting to an already legal
finite shape of greater size. The statement does *not* imply that the
original squarefree-sum sequence's best growth rate is known.

## Proof

Let c=2M>0. For each j=1,...,H choose distinct primes
p_j > max(c,H). Then c is invertible modulo p_j² and the congruence

    c q ≡ -j (mod p_j²)

has a unique residue solution u_j. As 0<j<p_j, no p_j divides u_j:
otherwise p_j would divide j. The Chinese remainder theorem combines
the u_j into a single residue r modulo Q=∏_j p_j² with gcd(r,Q)=1.
Dirichlet's theorem then supplies arbitrarily large primes q≡r (mod Q).

Pick q>2M and q>B. Then for any a,b∈F, the old sum a+b is a
positive squarefree integer less than q, so q(a+b) remains squarefree:
q is a fresh prime coprime to a+b. Thus qF is legal, with its original
cardinality and endpoint scaled exactly by q.

For every t=qM+j (1≤j≤H), the mixed sum

    qM+t = 2Mq+j

is divisible by p_j², and is not squarefree. Consequently there is
no legal extension in the whole interval. There is no dependence on a
particular enumeration of the seed and no assumption of independent
choices across candidate t.

## Concrete genuine 3-term adversarial seed

Take the already legal pattern F={1,5,21}. Its six pair sums are
2,6,10,22,26,42. Let H=7 and choose distinct primes

    (p1,...,p7) = (43,47,53,59,61,67,71).

The joint CRT modulus and compatible class are

    Q = 3362903168244475118301481
    r = 1263683960894138052299942.

The prime

    q = 31529812475094414117013271

satisfies q≡r (mod Q), q>42 and all seven conditions
p_j² | (42q+j). Therefore the genuine **three-term legal set**

    {q, 5q, 21q}

has **no legal extension in the next seven integer positions**.
This is only a finite witness. The theorem for arbitrary H is
proved by CRT/Dirichlet rather than numerical extrapolation.

## Precise Lean bridge

Work in `research/SingletonSquareTrap.lean` on a new branch
stacked on the prior **certified** PR #3. Five named declarations are
not necessary; the four new audited theorems are:

- `extend_linear_residue_square_trap`
- `all_linear_residue_square_traps`
- `prime_scale_legal_shape`
- `cofinally_long_gaps_for_every_legal_shape`

The all-K linear CRT construction uses ZMod inverse for the invertible
coefficient c, lifts to a coprime Nat residue, preserves all old
square traps, and discharges the final all-shapes theorem using
Mathlib's formalized Dirichlet theorem. The new theorem does not
assume a bound on the least prime in an arithmetic progression.

**Axiom/CI bar:** pinned Lean 4.35.0-rc2, exact-head, warning-fatal,
28 named `#print axioms`, whitelist
`propext`, `Classical.choice`, `Quot.sound`, zero sorryAx.
The unchanged root Challenge scaffold is not imported.

## Further strongest follow-up

An additional written consequence is that prime multiplication by
q>2M **preserves every odd-prime projection cardinality** of F:
at p≠q this is an invertible change of coordinates, and at p=q
the q-scaled residues remain distinct modulo q² because all a<q.
Thus a prefix already minimizing each local extension-density factor
remains locally saturated after prime scaling, including the new
prime q. This saturation-preservation strengthening is a **separate
Lean bridge** and should not inherit certification from the mixed-sum
gap theorem.

The surviving endpoint-dependent short-window written theorem is
compatible with all these arbitrarily large finite gap examples.
