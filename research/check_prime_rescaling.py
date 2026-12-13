"""Exact independent replay of the positive #1103 finite mechanisms.

No statement that these tests solve the infinite-sequence problem.
Uses explicit exceptions, so `python3 -O` does not erase controls.
"""
from math import isqrt


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def primes_through(n):
    return [p for p in range(2, n + 1) if prime(p)]


def squarefree(n):
    return n > 0 and all(n % (d*d) for d in range(2, isqrt(n) + 1))


def legal(F):
    return all(squarefree(a+b) for a in F for b in F)


def extension(F,t):
    return t not in F and legal(set(F)|{t})


def local(F,Q,t):
    return all((2*t) % (p*p) != 0 and
               all((t+a) % (p*p) != 0 for a in F)
               for p in primes_through(isqrt(2*t+max(F or {0})))
               if Q % (p*p) == 0)


def tail(F,Q,t):
    return all((2*t) % (p*p) != 0 and
               all((t+a) % (p*p) != 0 for a in F)
               for p in primes_through(isqrt(2*t+max(F or {0})))
               if Q % (p*p) != 0)


def scaling_iff():
    patterns=[{1},{47},{1,5},{1,5,21},{1,5,21,37}]
    instances=0
    for F in patterns:
        require(legal(F),('invalid-original-pattern',F))
        for p in primes_through(241):
            target={p*a for a in F}
            criterion=all((a+b)%p != 0 for a in F for b in F)
            require(legal(target)==criterion,('prime-scale-iff',F,p,target))
            if p>2*max(F):
                require(legal(target),('cofinal-prime-scale',F,p))
            instances+=1
    require(instances>250,('insufficient-coverage',instances))
    print('PASS exact prime-scaling iff:',instances,'genuine prime-pattern pairs')


def scalar_gap():
    tests=0
    for m in primes_through(400):
        if m<=10:
            continue
        require(extension({m},5*m),('fivefold-extension',m))
        require(all(not extension({m},c*m) for c in range(1,5)),
                ('minimal-scalar',m))
        require(5*m - m==4*m,('linear-gap',m))
        tests+=1
    require(tests>70,('too-few-primes',tests))
    print('PASS fivefold extension and 1..4 obstruction:',tests,'prime seeds')


def wheel_and_tail():
    patterns=[{1},{47},{1,5},{1,5,21}]
    local_count=0
    equivalence_count=0
    for F in patterns:
        require(legal(F),('wheel-base-not-legal',F))
        require(len({a%4 for a in F})==1 and all(a%2 for a in F),
                ('mod-four-lock',F))
        a0=min(F)
        M=max(F)
        for Q in (1,4,9,25,36,100,900,44100):
            for B in (0,5,23,75):
                t=a0+Q*(max(M,B)+1)
                require(t>max(M,B),('wheel-height',F,Q,B,t))
                require(t<=M+Q*(max(M,B)+1),('wheel-upper',F,Q,t))
                require(local(F,Q,t),('local-wheel-candidate',F,Q,t))
                local_count+=1
            for t in range(M+1,M+201):
                both=local(F,Q,t) and tail(F,Q,t)
                require(extension(F,t)==both,('two-tier-exact',F,Q,t,both))
                if extension(F,t):
                    require(t%4==a0%4,('extension-parity',F,t))
                equivalence_count+=1
    require(local({1},4,9) and not tail({1},4,9)
            and not extension({1},9),('wheel-does-not-imply-global',1,4,9))
    require(local_count==len(patterns)*8*4,('local-case-count',local_count))
    print('PASS same-prefix local wheel and height:',local_count,'cases')
    print('PASS exact local+tail ↔ real legal extension:',equivalence_count,'cases')
    print('PASS genuine local-only counterexample F={1}, Q=4, t=9')


def main():
    scaling_iff()
    scalar_gap()
    wheel_and_tail()
    print('PASS finite positive controls; no infinite-chain or analytic-sieve claim')


if __name__=='__main__':
    main()
