#!/usr/bin/env python3
from math import isqrt

def sf(n):
    return n > 0 and all(n % (d*d) for d in range(2, isqrt(n)+1))

def valid(a):
    return all(sf(x+y) for i,x in enumerate(a) for y in a[i:])

def legal(a,x):
    return sf(2*x) and all(sf(x+y) for y in a)

def saturation(a,x):
    # If p² > x + max(a), no new equality or opposite equality is possible.
    for p in range(3,isqrt(x+max(a))+1,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
        q=p*p
        before={y%q for y in a}
        after=before|{x%q}
        if len(after) != min(len(before)+1,(q-1)//2): return False
    return True

def witness(a, x, t):
    assert valid(a) and x>max(a) and legal(a,x) and saturation(a,x)
    b=a+[x]
    assert legal(b,x+t)
    assert not any(legal(b,y) for y in range(x+1,x+t))

if __name__ == "__main__":
    for a,x,t in [([1],5,16),([1,5],55721,64),([1,5,21],38657,80)]:
        witness(a,x,t)
        print(f"seed={a}, saturating extension={x}, next term={x+t}, gap={t}")
