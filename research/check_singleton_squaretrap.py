"""Independent integer checker for singleton legal-prefix gap traps.

Every test has an explicit exception path, including under python -O.
The all-length CRT-family theorem is proved in Lean, not by this checker.
"""
from math import gcd, isqrt


def require(ok, label):
    if not ok:
        raise ValueError(label)


def is_prime(n):
    if n < 2:
        return False
    return all(n % p != 0 for p in range(2, isqrt(n) + 1))


def sq_witness(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % (d*d) == 0), None)


def squarefree(n):
    return n > 0 and sq_witness(n) is None


def legal_singleton(m, t):
    return t != m and all(squarefree(x) for x in (2*m, 2*t, m+t))


def fixed_residue_fixture(r, Q, K, divs):
    require(is_prime(r) and r % 2 == 1 and squarefree(2*r),
            ('legal-prime-seed', r))
    require(gcd(r, Q) == 1, ('CRT-coprime', r, Q))
    require(len(divs) == K, ('count', K, divs))
    for j, d in enumerate(divs, 1):
        require(d > 1 and Q % (d*d) == 0 and (r+j) % (d*d) == 0,
                ('CRT-congruence', r, Q, K, j, d))
    for k in range(0, 50):
        m=r+k*Q
        if not is_prime(m):
            continue
        require(squarefree(2*m), ('prime-seed-legal', m))
        require(all((m+j) % (d*d) == 0 for j,d in enumerate(divs,1)),
                ('prime-progression', m, K))
        blocked=[]
        for t in range(m+1,m+2*K+2):
            require(not legal_singleton(m,t), ('illegal-window', m, t))
            blocked.append(t)
        # Find one extension nearby, proving the fixture is not a
        # dead-end construction caused by an illegal singleton seed.
        next_legal=next((t for t in range(m+2*K+2,m+2*K+401)
                         if legal_singleton(m,t)), None)
        require(next_legal is not None, ('missing-local-extension', m))
        yield (m, len(blocked), next_legal)


def check_inductive_crt():
    # Finite, independent replay of `extend_residue_square_trap`.
    # The Lean theorem certifies all K, not merely these four steps.
    r, Q, moduli = 0, 1, []
    for K in range(1, 5):
        p = max(Q, K) + 1
        while not is_prime(p):
            p += 1
        require(p > Q and p > K, ('fresh-prime', K, p, Q))
        require(gcd(Q, p) == 1, ('new-coprime-modulus', K))
        modulus = p*p
        desired = (-K) % modulus
        multiplier = ((desired-r)*pow(Q, -1, modulus)) % modulus
        r += Q*multiplier
        Q *= modulus
        moduli.append(p)
        require(gcd(r, Q) == 1, ('coprime-CRT-class', K))
        for j, d in enumerate(moduli, 1):
            require(Q % (d*d) == 0 and (r+j) % (d*d) == 0,
                    ('single-residue-square-trap', K, j, d))
    print(f'PASS recursive CRT steps 1..4; modulus digits={len(str(Q))}; '
          f'primes={moduli}')


def main():
    check_inductive_crt()
    fixtures=[
        (47, 4*49*25, 3, [2,7,5]),
        (241, 121*9*4*49, 4, [11,3,2,7]),
        (2887, 4*9*289*49, 5, [2,3,17,7,2]),
    ]
    for r,Q,K,divs in fixtures:
        cases=list(fixed_residue_fixture(r,Q,K,divs))
        require(len(cases) >= 1, ('no-prime-in-progression', r,Q))
        print(f'PASS residue {r} mod {Q}; K={K}; '
              f'{len(cases)} checked prime seeds; example {cases[0]}')
    # Repeated summands matter: a candidate with squarefree m+t but
    # even t is still illegal, because 4 divides 2*t.
    require(squarefree(47+48) and not legal_singleton(47,48),
            'self-sum boundary')
    # The original next-term target requires a genuinely legal F;
    # all primes used are odd and m+m is squarefree.
    for m in (47,241,2887):
        require(is_prime(m) and squarefree(m+m), ('seed legality',m))
    print('PASS ordinary and optimized finite boundary tests; all-K CRT theorem is Lean-certified')


if __name__ == '__main__':
    main()
