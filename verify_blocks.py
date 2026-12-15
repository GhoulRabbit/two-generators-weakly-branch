"""Finite checks for Section 9. No external packages. Run with assertions enabled."""
from math import factorial
from itertools import cycle
assert __debug__
H=2
B=factorial(2**(2*H+2))
R=B*B

def phases(a,c,omega,v):
    return omega*(R**a*4**c),omega*(1+R**a*2*4**c)+v

def period(d,a,omega,path):
    cut=omega*R**(a+1)
    t=1
    it=cycle(path)
    while t<cut:
        prev=t
        t*=next(it)
    assert t<d*cut and prev<cut<=t
    return t

counter=own=miss=outside=0
divisors=set()
for d in (2,3,4):
    for nv in (1,2):
        flags=range(1,nv+1) if nv>1 else [0]
        omega=factorial(d*(2*nv+1)) if nv>1 else 1
        for j in range(1,6):
            for path in ((2,),(d,),tuple(range(2,d+1)),(2,2,d)):
                t=period(d,j,omega,path)
                divisors.add(t)
                for other in flags:
                    targets=[phases(j,c,omega,other)[z] for c in range(H) for z in (0,1)]
                    assert len({x%t for x in targets})==2*H
                    table={}
                    for i,x in enumerate(targets):
                        for k,y in enumerate(targets):
                            table.setdefault((y-x)%t,[]).append((i,k))
                    for a in range(1,6):
                        U=omega*R**(a+1)
                        P=U*pow(factorial(d),(d*U-1).bit_length()+3,t)
                        for v in flags:
                            for c in range(H):
                                p,q=phases(a,c,omega,v)
                                for z in (0,1,2,7,41,979,10000001):
                                    shift=q-p+P*z
                                    pairs=table.get(shift%t,[])
                                    if v==other and a==j:
                                        assert pairs==[(2*c,2*c+1)]
                                        own+=1
                                    else:
                                        assert not pairs
                                        miss+=1
                                        if v!=other:outside+=1
                                    counter+=1
                    # Removing the two distinguishing labels leaves a direct hit.
                    p,q=phases(j,0,omega,other)
                    assert table[(q-p)%t]==[(0,1)]
# Check the omitted mass of truncated profiles.
from itertools import product
from fractions import Fraction as F
for d in range(2,9):
    for n in range(1,5):
        for digits in product(range(d),repeat=n):
            w=sum(F(a,d**i) for i,a in enumerate(digits,1))
            for m in range(n+1):
                kept=sum(F(a,d**i) for i,a in enumerate(digits[:m],1))
                assert 0<=w-kept<=F(1,d**m)
print('Distinct stopped periods:',len(divisors))
print('Translation tests:',counter)
print('Intended ordered pairs:',own)
print('Forbidden translations with no hits:',miss)
print('Of these, different level prefixes:',outside)
print('Finite expansions and tail estimates verified for d=2..8, lengths 1..4.')
