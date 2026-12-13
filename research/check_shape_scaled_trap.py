"""Independent exact integer replay for the all-shape seven-step witness.

The 26-digit prime q is checked by a recursive Lucas/Pratt certificate,
using only modular powers, gcd, and factorizations verified by multiplication.
No SymPy, probabilistic primality test, or optimized-mode assertions.
"""

from math import gcd, isqrt

Q = 3362903168244475118301481
R = 1263683960894138052299942
Q_PRIME = 31529812475094414117013271
P = [43, 47, 53, 59, 61, 67, 71]
SEED = [1, 5, 21]

# n -> (Lucas witness a, exact prime factorization of n-1).
# Every factor appears recursively. The certificate is fully self-checking.
PRATT = {
    2: (1, {}),
    3: (2, {2: 1}),
    5: (2, {2: 2}),
    7: (3, {2: 1, 3: 1}),
    11: (2, {2: 1, 5: 1}),
    13: (2, {2: 2, 3: 1}),
    23: (5, {2: 1, 11: 1}),
    29: (2, {2: 2, 7: 1}),
    43: (3, {2: 1, 3: 1, 7: 1}),
    67: (2, {2: 1, 3: 1, 11: 1}),
    97: (5, {2: 5, 3: 1}),
    193: (5, {2: 6, 3: 1}),
    547: (2, {2: 1, 3: 1, 7: 1, 13: 1}),
    25163: (2, {2: 1, 23: 1, 547: 1}),
    32563: (2, {2: 1, 3: 5, 67: 1}),
    6643033: (5, {2: 3, 3: 1, 11: 1, 25163: 1}),
    66707942349071: (11, {2: 1, 5: 1, 11: 2, 43: 1, 193: 1, 6643033: 1}),
    73325145290917242132589: (6, {2: 2, 3: 1, 29: 1, 97: 1, 32563: 1, 66707942349071: 1}),
    31529812475094414117013271: (11, {2: 1, 5: 1, 43: 1, 73325145290917242132589: 1}),
}


def check(ok, why):
    if not ok:
        raise ValueError(why)


def certified_prime(n, table=PRATT, proven=None):
    """Recursive Lucas criterion with complete, verified n-1 factors."""
    if proven is None:
        proven = set()
    check(n in table, ("missing-certificate", n))
    if n in proven:
        return
    if n == 2:
        check(table[n] == (1, {}), ("bad-base-case", n))
        proven.add(n)
        return
    a, factors = table[n]
    check(n > 2 and n % 2 == 1 and 1 < a < n, ("bad-witness", n))
    m = 1
    for p, exponent in factors.items():
        check(p < n and exponent > 0, ("bad-factor", n, p))
        certified_prime(p, table, proven)
        m *= p ** exponent
    check(m == n - 1, ("incomplete-factorization", n))
    check(pow(a, n - 1, n) == 1, ("fermat-failure", n))
    for p in factors:
        check(gcd(pow(a, (n - 1) // p, n) - 1, n) == 1,
              ("lucas-witness-failure", n, p))
    proven.add(n)


def small_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def squarefree_small(n):
    return n > 0 and all(n % (d * d) for d in range(2, isqrt(n) + 1))


def main():
    certified_prime(Q_PRIME)
    check(len(P) == 7 and len(set(P)) == 7, "primes-not-distinct")
    check(all(small_prime(p) and p > 42 for p in P), "bad-primes")
    check(Q == 1 if not P else Q == __import__("math").prod(p * p for p in P),
          "wrong-wheel")
    check((Q_PRIME - R) % Q == 0 and gcd(R, Q) == 1, "wrong-crt-class")
    check(all(squarefree_small(a + b) for a in SEED for b in SEED),
          "illegal-base-shape")
    check(Q_PRIME > 2 * max(SEED), "prime-scale-not-fresh")
    actual = [Q_PRIME * a for a in SEED]
    check(len(set(actual)) == len(SEED), "shape-cardinality-changed")
    for j, p in enumerate(P, 1):
        check((2 * max(actual) + j) % (p * p) == 0,
              ("missing-same-endpoint-trap", j, p))
    # Verify exact q-as-prime arithmetic implies all scaled old sums squarefree.
    check(all(gcd(Q_PRIME, a+b) == 1 for a in SEED for b in SEED),
          "prime-collides-with-old-sum")
    # Negative control: a damaged Lucas witness must be rejected even under -O.
    damaged = dict(PRATT)
    damaged[Q_PRIME] = (1, PRATT[Q_PRIME][1])
    try:
        certified_prime(Q_PRIME, damaged)
    except ValueError:
        pass
    else:
        raise ValueError("damaged-certificate-was-accepted")
    print("PASS deterministic recursive Lucas certificates:", len(PRATT),
          "nodes; all-shape H=7 actual legal 3-term witness")


if __name__ == "__main__":
    main()
