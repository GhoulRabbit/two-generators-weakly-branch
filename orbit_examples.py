"""Finite examples for the product argument in Section 8. Standard Python 3."""
from itertools import product, permutations
from functools import reduce

# Elements i+4j denote x -> i+(-1)^j x on Z / 4Z.
def mul(x, y):
    return (x % 4 + (-1)**(x//4)*(y%4)) % 4 + 4*((x//4) ^ (y//4))

def times(x, y):
    return tuple(mul(a, b) for a, b in zip(x, y))

def central(m):
    return tuple(2*((m >> i) & 1) for i in range(3))

def normal_kernels():
    # List all central subgroups of D8^3 meeting each individual factor trivially.
    for mask in range(1, 256, 2):
        ss = {m for m in range(8) if mask & (1 << m)}
        if not ss.isdisjoint({1,2,4}):
            continue
        if all(a^b in ss for a,b in product(ss,repeat=2)):
            yield ss

def canonical(x, kernel):
    return min(times(x,central(m)) for m in kernel)

def read_in_order(order, digits, spill):
    # The lifted value has the chosen diagonal entry, trivial earlier entries,
    # and possibly noncommuting later entries depending on that digit.
    lifts = []
    for j, d in enumerate(digits):
        row = [0]*3
        row[order[j]] = d
        for k in range(j+1,3):
            row[order[k]] = (d * (j+2) + k + spill*(1+d))%8
        lifts.append(tuple(row))
    return reduce(times, lifts)

def main():
    assert __debug__
    center = {x for x in range(8) if all(mul(x,y)==mul(y,x) for y in range(8))}
    assert center == {0,2}
    reps = (0,1,4,5)
    assert {mul(x,z) for x,z in product(reps,center)}==set(range(8))
    ks = list(normal_kernels())
    assert len(ks)==6
    cases=words=0
    for kernel in ks:
        for order in permutations(range(3)):
            for spill in range(8):
                vals = {canonical(read_in_order(order,t,spill),kernel)
                        for t in product(reps, repeat=3)}
                assert len(vals)==4**3
                cases += 1
                words += 4**3
    # Removing triangularity permits two identical diagonal lifts.
    bad = {times(times((a,a,0),(b,b,0)),(0,0,c)) for a,b,c in product(reps, repeat=3)}
    assert len(bad) < 4**3
    # Removing separation modulo the centers loses a factor equal to |kernel|.
    parity = {0,3,5,6}
    full = {canonical(read_in_order((0,1,2),d,5),parity)
            for d in product(range(8), repeat=3)}
    assert len(full)==8**3//len(parity)
    print('Central kernels preserving factor embeddings:',len(ks))
    print('Orders, kernels and spill patterns tested:',cases)
    print('Lifted words in the positive tests:',words)
    print('Distinct outputs per triangular test: 64 of 64')
    print('Without triangularity:',len(bad),'of 64')
    print('Without separation modulo the center:',len(full),'of 512')

if __name__=='__main__':
    main()
