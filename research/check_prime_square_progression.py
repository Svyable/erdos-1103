"""Independent arithmetic controls for the affine progression-count lemmas."""
from math import gcd

def require(ok, label):
    if not ok:
        raise ValueError(label)

def main():
    total=0
    for m in range(1,27):
        for c in range(0,31):
            if gcd(c,m)!=1:
                continue
            for a in range(0,23):
                for n in (0,1,2,3,7,23,71,124):
                    hits=[i for i in range(n) if (c*i+a)%m==0]
                    require(len(hits)<=n//m+1,("hit-budget",m,c,a,n))
                    require(all((i-j)%m==0 for i in hits for j in hits),
                            ("multiple-classes",m,c,a,n))
                    total+=1
    for m in range(1,12):
        for c in range(0,14):
            if gcd(c,m)!=1:
                continue
            for n in (0,1,4,16,55):
                shifts=(0,1,3,7,12)
                union={i for i in range(n) if any((c*i+a)%m==0 for a in shifts)}
                require(len(union)<=len(shifts)*(n//m+1),("union-budget",m,c,n))
                total+=1
    # Full outside-prime check, including every old mixed sum and
    # the *new diagonal*, on actual CRT progression candidates.
    for F in ((1,), (1, 5), (1, 5, 21)):
        P=(2, 3, 5)
        Q=1
        for p0 in P:
            Q *= p0*p0
        for p in (7, 11, 13, 17, 19):
            for t0 in (1, 5, 29, 71):
                for n in (0, 1, 5, 37, 175, 501):
                    bad=[i for i in range(n)
                         if (2*(t0+i*Q)) % (p*p) == 0
                         or any((t0+i*Q+a) % (p*p) == 0 for a in F)]
                    require(len(bad) <= (len(F)+1)*(n//(p*p)+1),
                            ("full-outside-prime-budget",F,P,p,t0,n))
                    total += 1
    # Negative control: non-coprime slopes can have many hits in one
    # short period, so coprimality cannot be dropped from the Lean lemma.
    m,c,a,n=4,4,0,8
    hits=[i for i in range(n) if (c*i+a)%m==0]
    require(len(hits)>n//m+1,"negative-control-not-falsified")
    print("PASS affine modular finite arithmetic tests:",total,"instances")

if __name__=="__main__":
    main()
