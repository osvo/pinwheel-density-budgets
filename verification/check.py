"""Exact small tests for Finite pinwheel covers under a density budget.

Python 3.10+, no third-party dependencies. The paper proofs do not rely
on these finite illustrations. All schedule comparisons below are exact.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, lcm
from collections import deque


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def mass(p):
    return sum((F(1, b) for b in p), F(0))


def legal(p, word):
    last = {}
    for t, i in enumerate(word):
        require(0 <= i < len(p), (t, i, len(p)))
        if i in last:
            require(t - last[i] >= p[i], (p, word, i, last[i], t))
        last[i] = t


def horizon(p):
    """Direct waits graph. Returns None for a reachable cycle, else h."""
    start = (0,) * len(p)
    todo = [start]
    edges = {}
    while todo:
        v = todo.pop()
        if v in edges:
            continue
        out = [tuple(p[j]-1 if j == i else max(0, a-1)
                     for j, a in enumerate(v)) for i, b in enumerate(v) if b == 0]
        edges[v] = out
        todo.extend(out)
    indegree = dict.fromkeys(edges, 0)
    for out in edges.values():
        for v in out:
            indegree[v] += 1
    todo = deque(v for v, d in indegree.items() if not d)
    lengths = dict.fromkeys(edges, 0)
    seen = 0
    while todo:
        u = todo.popleft()
        seen += 1
        for v in edges[u]:
            lengths[v] = max(lengths[v], lengths[u]+1)
            indegree[v] -= 1
            if indegree[v] == 0:
                todo.append(v)
    if seen < len(edges):
        return None
    return max(lengths.values())+1


def boundary_checks():
    count = finite = above = tight = 0
    for k, u in enumerate([1, 2, 5, 13, 34, 89]):
        best = 0
        for p in combinations_with_replacement(range(1, 10), k):
            d = mass(p)
            s = 1+sum(b-1 for b in p)
            h = horizon(p)
            count += 1
            if d < 1:
                require(h is not None, p)
            if d == 1:
                tight += 1
            if d > 1 and (h is None or h > 3*s-2):
                above += 1
                require(any((d-1)*b*(s-b+1) >= 1 for b in p), p, s, h, d)
            if h is not None:
                finite += 1
                if d <= 1:
                    require(h <= min(s, u), p, d, h, s, u)
                    best = max(h, best)
                if d-1 < F(1, u*u):
                    require(h <= 3*u, p, d, h)
            if k <= 3:
                q = (2,) + tuple(2*v for v in p)
                require(mass(q) == (1+d)/2, p)
                require(horizon(q) == (None if h is None else 2*h), p)
        print(f"  size {k}, largest h observed at density <= 1 with periods <= 9: {best}")
    for k in range(8):
        p = tuple(2**(i+1) for i in range(k))
        w = [(i & -i).bit_length()-1 for i in range(1, 2**k)]
        legal(p, w)
        require(mass(p) == 1-F(1, 2**k), p)
    print(f"Wait graphs: {count} teams, {finite} failures, {tight} at equality, "
          f"{above} long or perpetual covers above one.")


def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


class Oracle:
    """Optimize over partitions of slots, allowing all integer periods.

    A class with at least two slots can take as its period the smallest
    successive gap. A singleton has infimum cost zero, never attained.
    Values in the dynamic program are compared lexicographically by
    (rate in common units, whether an arbitrarily small cost is needed).
    The lowest remaining slot selects a canonical next class.
    """
    def __init__(self, nmax):
        self.unit = lcm(*range(1, nmax+1))
        inf = (nmax+1)*self.unit
        cost = [0]*(1 << nmax)
        for mask in range(1, 1 << nmax):
            v = list(positions(mask))
            b = min((y-x for x, y in zip(v, v[1:])), default=0)
            if b:
                cost[mask] = self.unit // b

        @lru_cache(None)
        def table(mask):
            if mask == 0:
                return [(0, False, 0)]
            pivot = mask & -mask
            rem = mask ^ pivot
            best = [(inf, True, 0)]*(mask.bit_count()+1)
            sub = rem
            while True:
                block = sub | pivot
                for j, (val, loose, _) in enumerate(table(rem ^ sub), 1):
                    if val != inf:
                        candidate = (val+cost[block], loose or sub == 0, block)
                        if candidate < best[j]:
                            best[j] = candidate
                if sub == 0:
                    break
                sub = (sub-1) & rem
            return best

        self.table = table

    def solution(self, n, rho):
        mask = (1 << n)-1
        for k, (val, needs, _) in enumerate(self.table(mask)):
            residual = rho-F(val, self.unit)
            if residual > 0 or (residual == 0 and not needs):
                break
        else:
            raise ValueError((n, rho))
        p, word = [], [-1]*n
        for j in range(k, 0, -1):
            block = self.table(mask)[j][2]
            v = list(positions(block))
            if len(v) == 1:
                b = 1+int(k/residual)
            else:
                b = min(y-x for x, y in zip(v, v[1:]))
            for i in v:
                word[i] = len(p)
            p.append(b)
            mask ^= block
        require(mask == 0 and len(p) == k and mass(p) <= rho, n, rho, p)
        legal(p, word)
        return tuple(p), tuple(word)


def weight(z):
    return z if z <= F(1, 2) else 1-F(1, 4)/z


def endpoint_checks(limit=12):
    tested = 0
    for n in range(4, limit+1):
        for mask in range(1 << n):
            v = list(positions(mask))
            gap = min((y-x for x, y in zip(v, v[1:])), default=n+2)
            for p in range(1, gap+1):
                s = 1+F(n-1, p)-len(v)
                require(s >= 0 and (not v or s >= F(v[0], p)), v, p)
                if n % p == 0:
                    require(s >= 1-F(1, p), v, p, n)
                if p <= n:
                    missed = sum(not (mask >> a & ((1 << p)-1))
                                 for a in range(n-p+1))
                    require(missed <= p*s, v, p, n, missed)
                total = 0
                for H in range(1, n//4+1):
                    x = H-1
                    total += p+n-1-2*x-p*sum(x <= a < n-x for a in v)
                    m, r = divmod(H, p)
                    avg = F(total, H*p)
                    exact = F(m*p*(p-1)+r*(r-1), H*p)
                    require(avg >= exact >= weight(F(H, p))-F(1, p),
                            n, v, p, H, avg, exact)
                    tested += 1
    print(f"Trimmed endpoint estimates: {tested} masks, periods and trimming lengths.")


def greedy(rho, n):
    """Explicit list of (period, residue), stopping with positive slack."""
    require(0 < rho <= F(3, 4) and n >= 1)
    v = rho
    levels = []
    extra_one = False
    while True:
        i = len(levels)+1
        q0 = 1/(2*v)
        if q0 > n and not extra_one:
            break
        if extra_one:
            q = 1
            extra_one = False
        elif v > F(1, 2):
            q = 1
        elif v >= F(9, 20):
            q = 3
            extra_one = True
        else:
            q = int(q0)+1
        require(q > q0, (rho, n, q0, q))
        levels.append((2**i*q, 2**(i-1)))
        v = 2*v - F(1, q)
        require(len(levels) < 100 and v > 0, (rho, n, v))
    delta = rho-mass(p for p, r in levels)
    require(delta == v/2**len(levels) and 0 < delta and delta*(n-1) < 1)
    return levels, delta


def cover_by_levels(n, rho):
    d = (int(1/(1-rho))).bit_length()-1
    a = max(0, d-1)
    scale = 2**a
    m = n//scale
    rho2 = 1-(1-rho)*scale
    levels = [(2**i, 2**(i-1)) for i in range(1, a+1)]
    if m:
        tail, delta = greedy(rho2, m)
        # Number slots 1,...,n. The compressed slot j=0,...,m-1 is
        # physical slot (j+1)*scale. Residues below are first visits.
        levels.extend((scale*p, scale*(r+1)) for p, r in tail)
        require(rho-mass(p for p, r in levels) == delta/scale)
    p = []
    word = [-1]*n
    for period, first in levels:
        for x in range(first, n+1, period):
            require(word[x-1] == -1, (rho, n, x))
            word[x-1] = len(p)
        p.append(period)
    extra = rho-mass(p)
    require(extra > 0)
    singleton = int(n/extra)+1
    for j, label in enumerate(word):
        if label == -1:
            word[j] = len(p)
            p.append(singleton)
    legal(p, word)
    require(mass(p) <= rho, (p, word))
    return p, word


def progression_checks():
    tests = wraps = 0
    for i in range(1, 8):
        for q in range(1, 18):
            r, p = 2**(i-1), 2**i*q
            for n in range(1, 2*p+2):
                u = F((n-1) % p, p)
                count = len(range(r, n, p))
                s = 1+F(n-1, p)-count
                require(s == u+int(u < F(1, 2*q)) and s <= 1+F(1, 2*q), i, q, n)
                tests += 1
                wraps += s > 1
    require(wraps > 0)
    print(f"Progression offsets: {tests} exact counts, including {wraps} with slack > 1.")
    for m in range(1, 12):
        for n in range(1, 2**m+3):
            val = sum(1+F(n-1, 2**i)-len(range(2**(i-1), n, 2**i))
                      for i in range(1, m+1))
            require(val == m-F((n-1) % 2**m, 2**m), m, n)
    tested = 0
    for den in range(2, 30):
        for num in range(1, den):
            if gcd(num, den) > 1:
                continue
            rho = F(num, den)
            for n in [1, 2, 3, 5, 7, 9, 17, 63, 127, 231, 1024]:
                cover_by_levels(n, rho)
                tested += 1
    print(f"Explicit disjoint covers and density checks: {tested}.")


def oracle_checks(limit):
    oracle = Oracle(limit)
    tested = forced = 0
    for den in range(2, 15):
        for num in range(1, den):
            if gcd(num, den) != 1:
                continue
            rho = F(num, den)
            eta = 1-rho
            g = [0]
            for n in range(1, limit+1):
                p, word = oracle.solution(n, rho)
                k = len(p)
                g.append(k)
                require(g[n] >= g[n-1] and 1 <= k <= n)
                slack = [1+F(n-1, b)-word.count(i) for i, b in enumerate(p)]
                e = k-n+(n-1)*rho
                require(e >= 0 and e == (n-1)*(rho-mass(p))+sum(slack))
                for H in range(1, (n-1)//4+1):
                    if e <= H*rho:
                        require(any(1 <= d*rho <= 16*H and (n-1) % d <= 2*H
                                    for d in p), rho, n, p, H)
                        forced += 1
                require(k <= len(cover_by_levels(n, rho)[0]))
                tested += 1
            if rho in [F(1, 3), F(1, 2), F(2, 3), F(3, 4)]:
                print(f"  rho={rho}: g(1),...,g({limit}) =", *g[1:])
            if rho == F(1, 2):
                require(g[9] == 6)
            # For k < g(limit), all the values of L_k are determined here.
            for k in range(1, g[-1]):
                L = max(i for i, v in enumerate(g) if v <= k)
                G = k-rho-eta*L
                require(G >= 0)
                for n in range(1, limit+1):
                    e = g[n]-rho-eta*n
                    for y in [G, G/2, F(0), F(1), max(F(0), e-rho)]:
                        if G >= y and k-rho-y < eta*n <= k+1-rho-y:
                            require(e >= y)
                        z = rho+eta*(n-1)+y
                        if e >= y+rho and k == -(-z//1):
                            require(G >= y)
    require(forced > 0)
    print(f"Necessary divisors: {forced} cases of small excess.")
    print(f"Optimal teams from exact set partitions: {tested} budget and window pairs.")


def residue_checks():
    """One complete period, so each calculated mean is exact."""
    count = 0
    for i in range(1, 4):
        eps = F(1, (i+1)**2)
        for q in range(6, 25):
            for r in range(q+1, 26):
                g = gcd(q, r)
                a, b = 2**i*q, 2**i*r
                joint = lcm(a, b)
                # Each trial fixes a residue modulo gcd(a,b).
                for base in range(gcd(a, b)):
                    left = right = both = trials = 0
                    for t in range(base, joint, gcd(a, b)):
                        first = eps/2 <= F(t % a, a) < eps
                        second = eps/2 <= F(t % b, b) < eps
                        left += first
                        right += second
                        both += first and second
                        trials += 1
                    require(trials*both == left*right, i, q, r, base)
                    require(abs(F(left, trials)-eps/2) <= F(g, q))
                    require(abs(F(right, trials)-eps/2) <= F(g, r))
                    count += 1
    print(f"Conditional pair independence and discrepancy: {count} complete fibers.")


def shifted_checks():
    """Small complete periods. Restrict each prime to at most one shift."""
    tested = grids = 0
    for c in [(5, 7, 11), (5, 25, 35, 49), (7, 11, 49, 77),
              (9, 15, 25), (11, 13, 17), (5, 7, 35, 55)]:
        mod = lcm(*c)
        for u in range(1, 7):
            if any(gcd(d, j) != 1 for d in c for j in range(2, u+1)):
                continue
            misses = [not any(n % d == 0 for d in c) for n in range(mod)]
            all_miss = [all(misses[(n-s) % mod] for s in range(1, u+1))
                        for n in range(mod)]
            rate = F(sum(all_miss), mod)
            require(rate <= F(sum(misses), mod)**u, c, u)
            tested += 1
            for base in (1, 2, 4):
                for a, b in ((2, 15), (1, 7), (3, 16), (5, 21)):
                    # Conditional grid mesh on each residue modulo base*mod.
                    size = b//gcd(b, base*mod)
                    cut = F(1, 5)
                    good = sum(all_miss[(t//base) % mod] and 5*((t*a) % b) <= b
                               for t in range(base*mod*size))
                    require(F(good, base*mod*size) <= (cut+F(1, size))*rate)
                    grids += 1
    print(f"Shifted divisor events: {tested} full periods and {grids} joint grids.")


def small_budget_checks():
    """Exercise the upper construction, checking all arithmetic as fractions.

    These trials allow the whole grid interval, keeping the smallest positive
    remainder that occurs. They do not test any asymptotic constant.
    """
    stats = [0, 0, 0]
    for rho in (F(1, 257), F(2, 2019), F(5, 4096), F(1, 2048)):
        R = 1/rho
        for n in [10**5+j*9719 for j in range(20)]+[10**7+503*j for j in range(6)]:
            t = n-1
            delta, used, slack, i, aps = rho, 0, F(0), 1, []
            while True:
                h = i.bit_length()-1
                base, a = 2**(2*h+2), 2**h*(2*(i-2**h)+1)
                Q = 1/(base*delta)
                require(0 < a < base <= 4*i*i)
                require(Q >= R*F(3, 2)**(i-1)/(4*i*i) >= R/64)
                last = Q**20 >= n**11
                old = delta
                if last:
                    q = int(Q)+1
                else:
                    y = R/64
                    while y < Q:
                        y *= F(3, 2)
                    lo, hi = int(y)+1, int(2*y)
                    tup = min(((t//base % v, v) for v in range(lo, hi+1)
                               if t//base % v > 0), default=None)
                    require(tup is not None)
                    rem, q = tup
                    require(Q < q <= 3*Q)
                p = base*q
                delta -= F(1, p)
                count = len(range(a, n, p))
                cost = 1+F(t, p)-count
                require(all((a-r) % gcd(p, m) for m, r in aps))
                aps.append((p, a))
                require(0 < delta and 0 <= cost <= 1+F(1, q))
                if not last:
                    require(delta <= 2*old/3 and cost < F(rem+1, q))
                else:
                    require(delta <= 1/(base*Q*Q))
                slack += cost
                used += count
                stats[0] += 1
                if last:
                    break
                i += 1
                require(i < 100)
            # A congruence progression may have no visits.
            k = len(aps) + (n-used)
            require(used <= n and k-n+t*rho == slack+t*delta)
            z = t*rho % 1
            require((k-n+t*rho-z).denominator == 1)
            stats[1] += 1
            stats[2] += k-n+t*rho < 1
    print(f"Small-budget schedules: {stats[0]} classes in {stats[1]} covers,"
          f" including {stats[2]} attaining the integer capacity bound.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, choices=range(9, 16), default=12,
                        help="maximum length for the set-partition oracle")
    args = parser.parse_args()
    boundary_checks()
    endpoint_checks()
    progression_checks()
    oracle_checks(args.limit)
    residue_checks()
    shifted_checks()
    small_budget_checks()
    print("All finite checks passed.")

