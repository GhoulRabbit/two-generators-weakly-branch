"""Finite tests of the two-generator proof. Python 3.10+, standard library.

A vertex on the binary tree is a residue modulo 2**n, least significant
bit first. All depths below are literal depths. The action is evaluated
sparsely. There is no table of 2**n leaves.
"""
from itertools import product
from math import factorial

r,D,h,M = 2,3,2,8
U = 2**(2*h+2)
steps = [800,855,1620,1700,2440,2600]
# On each of four subtrees g is translation by a nonzero integer.
speed = [5,-7,6,12]
cycles = [(z,j) for z,b in enumerate(speed) for j in range(abs(b)&-abs(b))]
assert len(cycles)==8 and len(cycles)<=D**r
def coords(C):
    z,j = C
    return z+4*j,4*speed[z],4*(abs(speed[z])&-abs(speed[z]))
def shift(x,k,m):
    return (x+4*k*speed[x%4]) % (1<<m)
def period(C,n):
    return (1<<n)//coords(C)[2]
def tau(n):
    return (1<<n)-1
def contains(pos,w):
    k,a=pos
    n,b=w
    return k<=n and b&tau(k)==a
def disjoint(S):
    rows={}
    for k,x in sorted(S):
        if any((x&tau(t)) in cells for t,cells in rows.items()):
            return False
        rows.setdefault(k,set()).add(x)
    return True

def phases():
    count=0
    for h0 in range(2,7):
        threshold=2**(2*h0+2)
        colors=[1<<j for j in range(2*h0)]
        for t in [threshold,threshold+1,2*threshold-1,7*threshold]:
            for c in range(h0):
                a,b=colors[2*c:2*c+2]
                assert [(p,q) for p in colors for q in colors if (q-p-(b-a))%t==0]==[(a,b)]
                count+=len(colors)**2
    return count

def digits(k):
    return divmod(k,D)
def origin(C,n,p,avoid):
    root,v,gap=coords(C)
    # Pick an origin with the designated phase, respecting old base sites.
    for k in range(5000):
        t=k-4096
        u=(root+(p+t*U)*v)&tau(n)
        if all(not contains(old,(n,u)) for old in avoid):
            return u,k
    raise AssertionError("origin exhausted")
def codes(i,C,j):
    a=1<<(2*(i%h))
    P=factorial(2*U)<<(steps[i-h] if i>=h else 0)
    s=[1+l*D+y for l,y in enumerate(digits(cycles.index(C)))]
    return [P*j]+[a+P*(x*M*M+M*j) for x in s]
data=[]
bases=[[],[]]
avoided=0
positions=[]
targets=[]
for i,n in enumerate(steps):
    records={}
    for C in cycles:
        delta=1<<(2*(i%h))
        u,t=origin(C,n,delta,bases[i%h])
        avoided+=bool(t)
        for j,bits in enumerate(product(range(2),repeat=r+1)):
            offs=codes(i,C,j)
            assert max(offs)*3 < period(C,n)
            for s,k in enumerate(offs):
                v=shift(u,k,n)
                base=shift(v,-delta if s else 0,n)
                assert v not in records
                positions.append((n,v))
                bases[i%h].append((n,base))
                records[v]=(u,k,bits[s])
            targets.append((i,C,u,j,bits,offs))
    data.append(records)
assert avoided>0
assert disjoint(positions) and all(disjoint(s) for s in bases)

# The two local actions are +1 and multiplication by 3. Nonzero sections
# of g act on the suffix as carries, which must be retained in conjugates.
def local(x,n,b,sign,m):
    y=x>>n
    if b:
        y *= 3 if sign>0 else pow(3,-1,1<<(m-n))
    else:
        y+=sign
    return ((x&tau(n))+(y<<n))&tau(m)
def signal(x,sign,m):
    for n,records in zip(steps,data):
        if n>=m: break
        q=records.get(x&tau(n))
        if q is not None:
            u,k,b=q
            y=shift(x,-k,m)
            assert y&tau(n)==u
            return shift(local(y,n,b,sign,m),k,m)
    return x
def inv(word):
    return [(i,-sign) for i,sign in reversed(word)]
def nest():
    w=[(0,1)]
    for i in range(1,r+1):
        w=w+[(i,1)]+inv(w)+[(i,-1)]
    return list(reversed(w))
word=nest()
pairtests=wordtests=nontrivial=carrytests=decoded=0
for i,C,u,j,bits,offs in targets:
    if i+2>=len(steps):continue
    n,m=steps[i],steps[i+2]
    w=shift(u,offs[0],n)
    moves=[o-offs[0] for o in offs]
    active={(d,v) for d,v in positions if d<m}
    for k in moves[1:]:
        other={(d,shift(v,-k,d)) for d,v in positions if d<m}
        # Test all unequal-depth containments in both directions.
        for d1 in sorted({d for d,x in active}):
            A={x for d,x in active if d==d1}
            for d2 in sorted({d for d,x in other}):
                B={x for d,x in other if d==d2}
                if d1==d2:continue
                k0=min(d1,d2)
                assert {x&tau(k0) for x in A}.isdisjoint({x&tau(k0) for x in B})
                pairtests+=len(A)*len(B)
        active &= other
        assert all(d==n for d,x in active)
    assert active=={(n,w)}
    decoded+=1
    probes=[w+(b<<n) for b in [0,1,2,3,7,tau(m-n),tau(m-n)//3]]
    probes += [x for d,x in positions if d<m][::29]
    probes += list(range(8))
    for x in probes:
        z=x
        for s,sign in word:
            k=moves[s]
            z=shift(signal(shift(z,k,m),sign,m),-k,m)
        if x&tau(n)==w:
            y=shift(x,-offs[0],m)
            for s,sign in word:y=local(y,n,bits[s],sign,m)
            y=shift(y,offs[0],m)
            nontrivial+=z!=x
            carrytests+=any((shift(x,k,m)>>n)!=(x>>n) for k in moves[1:])
        else:
            y=x
        assert z==y
        wordtests+=1
assert nontrivial and carrytests,(nontrivial,carrytests,wordtests)
print("Phase comparisons",phases())
print("Marked sites, including two later steps",len(positions))
print("Origins moved to avoid an earlier site",avoided)
print("Unequal-depth comparisons",pairtests)
print("Rows isolated by the two shifts",decoded)
print("Leaf comparisons for full commutator words",wordtests)
print("Nontrivial outputs",nontrivial)
print("Tests involving a nonzero carry",carrytests)

# Rigid factors D8 x D8. Enumerate every normal subgroup using its
# conjugacy classes and check all intersections and centers modulo it.
def pairs():
    A=tuple(product(range(4),range(2)))
    def mul(a,b):
        x,u=a;y,v=b
        return ((x+(-1 if u else 1)*y)%4,u^v)
    G=list(product(A,A))
    prod=[[G.index((mul(a,b),mul(c,d))) for b,d in G] for a,c in G]
    inv=[a.index(0) for a in prod]
    def comm(i,j):
        return prod[prod[prod[i][j]][inv[i]]][inv[j]]
    def closure(S):
        a={0}
        fresh=[0]
        while fresh:
            i=fresh.pop()
            for j in S:
                k=prod[i][j]
                if k not in a:
                    a.add(k);fresh.append(k)
        return frozenset(a)
    allG=range(len(G))
    normals={frozenset({0})}
    queue=list(normals)
    basic=set()
    for i in allG:
        basic.add(closure({prod[prod[j][i]][inv[j]] for j in allG}))
    while queue:
        s=queue.pop()
        for b in basic:
            if b<=s: continue
            f=frozenset(prod[i][j] for i in b for j in s)
            if f not in normals:
                normals.add(f)
                queue.append(f)
    factors=({i for i in allG if G[i][1]==A[0]},
             {i for i in allG if G[i][0]==A[0]})
    count=glued=symm=0
    for N in normals:
        assert all(comm(i,j) in N for i in N for j in allG)
        z=[]
        lengths=[]
        for F in factors:
            order=len(F)//len(F&N)
            lengths.append(order)
            ctr=sum(all(comm(i,j) in N for j in F) for i in F)//len(F&N)
            z.append(ctr)
            for a in F:
                centralizer=sum(comm(i,a)==0 for i in F)
                fixed=sum(comm(i,a) in N for i in F)//len(F&N)
                assert ctr<=fixed<=centralizer
                gamma=F
                for k in range(1,4):
                    gamma=closure({comm(i,j) for i in gamma for j in F})
                    assert len(F)<=len(gamma)*centralizer**k
                count+=1
        loss=lengths[0]*lengths[1]*len(N)//64
        assert 1<=loss<=min(z)
        glued+=loss>1
        if all(G.index(G[i][::-1]) in N for i in N):
            assert lengths[0]==lengths[1]
            symm+=1
    print("Normal subgroups of the two rigid factors",len(normals))
    print("Kernels with overlapping factor images",glued)
    print("Kernels invariant under swapping the factors",symm)
    print("Center and fixed coset checks",count)
    print("Lower central index comparisons",3*count)
if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked")
pairs()
