"""Finite diagnostics for Sections 9-14. No external dependencies.

These examples test identities, thresholds and negative controls, not
asymptotics or abstract profinite universality. Run without -O.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random


def stop(base, floor):
    t = 1
    while t < floor:
        t *= base
    return t


def addresses():
    # Replace an interior cylinder by its children. At d=3 use stopped
    # periods supported at two different primes on the same address list.
    totals = [0, 0, 0]
    for d, bases in [(2, (2,)), (3, (2, 3))]:
        words = [(k,) for k in range(1, d)]
        words += [(0, k) for k in range(1, d)]
        words += [(0, 0, k) for k in range(d)]
        assert sum(Q(1, d ** len(x)) for x in words) == 1
        for h in (2, 3):
            M = h + 1
            J = max(d, 8*M*M)
            R = factorial(J)**2
            S = {x: sum(a*R**j for j, a in enumerate(x, 1)) for x in words}
            U = {x: R**(len(x)+1) for x in words}
            outer = {x: 3*M*M+S[x] for x in words}

            def position(x, k, flag):
                return M*(k+1)+S[x] if flag else k

            classes = range(1, h+1)
            inner = list(product(classes, (0, 1)))
            extended = list(product(classes, (0, 1), (0, 1)))
            for base, y in product(bases, words):
                t = stop(base, U[y])
                assert U[y] <= t <= d*U[y]
                marks = {(k, a, s): (position(y, k, a)+s*outer[y]) % t
                         for k, a, s in extended}
                assert len(set(marks.values())) == len(marks)
                totals[0] += 1
                for x in words:
                    for k in classes:
                        delta = position(x, k, 1)-position(x, k, 0)
                        for shift in [delta, delta + U[x]*t,
                                      delta + U[x]*43, delta - U[x]*173]:
                            hits = [(i, j) for i, j in product(inner, repeat=2)
                                    if (position(y, *i)+shift-position(y, *j)) % t == 0]
                            # An arbitrary multiple of U[x] isolates the address.
                            # Actual reading also needs the stopped period to divide
                            # the multiple, so test the stronger equality separately.
                            expected = [((k, 0), (k, 1))]
                            if x != y or (shift-delta) % t:
                                expected = []
                            assert hits == expected
                            totals[1] += len(inner)**2
                    hits = {(a, b) for a, b in product(marks, repeat=2)
                            if (marks[a]+outer[x]-marks[b]) % t == 0}
                    expected = {((k, a, 0), (k, a, 1)) for k, a in inner}
                    assert hits == (expected if x == y else set())
                    totals[2] += len(marks)**2
            # Deliberately violate incomparability. Appending zero can produce
            # the same address, so an arbitrary list of words would not work.
            assert sum(a*R**j for j, a in enumerate((1, 0), 1)) == S[(1,)]
    print("Stopped periods, inner comparisons, outer comparisons:", *totals)
    print("Prefix counterexample with a trailing zero: detected")


def rounding():
    rng = Random(556)
    cases = 0
    for d in (2, 3, 4):
        size = count = actual = loss = 0
        for n in range(1, 7):
            k = d**n
            weight = d**(7*n)
            for j in range(k):
                # Deliberately include slopes 0, 1, and awkward fractions.
                increment = [0, weight, rng.randrange(weight+1)][j % 3]
                picked = (k*increment)//weight
                assert 0 <= picked <= k
                size += weight
                count += increment
                actual += picked*(weight//k)
                loss += weight//k
                assert 0 <= count-actual < loss
                assert 0 <= actual <= size
                cases += 1
    print("Cumulative rounding checks:", cases)


def gap(n, length):
    """Enumerate binary increment words for a given starting and ending time."""
    low = [[n+length+1]*(length+1) for _ in range(length+1)]
    high = [[-1]*(length+1) for _ in range(length+1)]
    for bits in product((0, 1), repeat=length):
        end = sum(bits)
        part = 0
        for i in range(length+1):
            low[end][i] = min(low[end][i], part)
            high[end][i] = max(high[end][i], part)
            if i < length:
                part += bits[i]
    for end in range(length+1):
        for i in range(length+1):
            assert low[end][i] == max(0, end-(length-i))
            assert high[end][i] == min(end, i)
    return low, high


def samples():
    words = rows = 0
    for n in range(1, 15):
        low, high = gap(n, n)
        words += 2**n
        for k in range(n+1):
            a = Q(k, n)
            floor = min(Q(k+v, n+j) for j, v in enumerate(low[k]))
            ceil = max(Q(k+v, n+j) for j, v in enumerate(high[k]))
            assert floor == a/(2-a)
            assert ceil == 2*a/(1+a)
            if n == 8 and k == 4:
                print("Samples at 8 and 16, both ratios 1/2:", floor, ceil)
            rows += 1
    print("Binary gap words, endpoint tests:", words, rows)

    # Exhaust all two-endpoint crossings on an integral grid. Both
    # directions must be attainable, including equality at the thresholds.
    tests = 0
    for n in range(1, 35):
        for R in range(1, 8):
            for a in range(n+1):
                for b in range(a, n+1):
                    down = R*a in range(b, b+n*(R-1)+1)
                    up = R*b in range(a, a+n*(R-1)+1)
                    assert (down and up) == (b <= R*a and n-a <= R*(n-b))
                    tests += 1
                    if (n, R, a, b) in [(3, 2, 1, 2), (4, 2, 1, 3)]:
                        print("Both crossings at ratio 2:", Q(a,n), Q(b,n), down and up)
    print("Two-endpoint tests:", tests)


def lifting():
    # Test every admissible pair of losses up to a common padding.
    tests = 0
    for step in range(1, 130):
        pad = int(step**0.5)
        for i, j in product(range(pad+1), repeat=2):
            assert abs((step-i)-(step-j)) <= pad
            tests += 1
    print("Equal-index padding tests:", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    addresses()
    rounding()
    samples()
    lifting()
    print("All finite diagnostics passed.")
