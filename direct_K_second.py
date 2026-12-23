"""K_m(N), m<N, by a direct search over all orders 0,c,d,... with c,d in S={1..m}; agent 0 is s. Shares no code with direct_K.py: other variables
(only the implication "x prefers w to z, or y prefers z to w, implies that the window (w,x,y,z) is good" is encoded) and another direct search.
Naming: agent N, outside S, ranks 1>2>..>m and m+1>..>N-1.
usage: python direct_K_second.py solver m N [N ...]      solver: cadical153, glucose4, ..."""
import sys, itertools, time
from pysat.solvers import Solver


class Enc:
    """pr(i,a,b): literal 'i prefers a to b'. g(w,x,y,z): literal forced true when the window is good."""

    def __init__(self, N, solver):
        self.N = N
        self.s = Solver(name=solver)
        self.nv = 0
        self.nc = 0
        self.P = {}
        self.G = {}
        for i in range(1, N + 1):
            oth = [a for a in range(N + 1) if a != i]
            for a, b in itertools.combinations(oth, 2):
                self.P[i, a, b] = self.new()
            for a, b, c in itertools.combinations(oth, 3):
                ab, bc, ac = self.P[i, a, b], self.P[i, b, c], self.P[i, a, c]
                self.add([-ab, -bc, ac])
                self.add([ab, bc, -ac])

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.nc += 1
        self.s.add_clause(c)

    def pr(self, i, a, b):
        return self.P[i, a, b] if a < b else -self.P[i, b, a]

    def g(self, w, x, y, z):
        # window read backwards is the same window
        key = (w, x, y, z) if w < z else (z, y, x, w)
        v = self.G.get(key)
        if v is None:
            v = self.G[key] = self.new()
            w, x, y, z = key
            self.add([-self.pr(x, w, z), v])
            self.add([-self.pr(y, z, w), v])
        return v

    def profile(self):
        mod = set(l for l in self.s.get_model() if l > 0)
        prof = {}
        for i in range(1, self.N + 1):
            oth = [a for a in range(self.N + 1) if a != i]
            score = {a: sum(1 for b in oth if b != a and (self.pr(i, a, b) in mod if self.pr(i, a, b) > 0 else -self.pr(i, a, b) not in mod)) for a in oth}
            prof[i] = sorted(oth, key=lambda a: -score[a])
        return prof


# ---------- direct side (reads only the profile) ----------
def ranks(prof):
    return {i: {a: k for k, a in enumerate(L)} for i, L in prof.items()}


def bad(R, w, x, y, z):
    return R[x][z] < R[x][w] and R[y][w] < R[y][z]


def has_order(R, N, m):
    """depth first: a stable order 0,c,d,... with c,d in 1..m, or None"""
    def rec(o, rest):
        if not rest:
            return o
        for a in sorted(rest):
            if len(o) <= 2 and a > m:
                continue
            if len(o) >= 3 and bad(R, o[-3], o[-2], o[-1], a):
                continue
            r = rec(o + [a], rest - {a})
            if r:
                return r
        return None
    return rec([0], frozenset(range(1, N + 1)))


solver, m = sys.argv[1], int(sys.argv[2])
for N in map(int, sys.argv[3:]):
    assert m < N
    t0 = time.time()
    E = Enc(N, solver)
    for a in list(range(1, m)) + list(range(m + 1, N - 1)):
        E.add([E.pr(N, a, a + 1)])
    cnt = 0
    for c, d in itertools.permutations(range(1, m + 1), 2):
        for p in itertools.permutations([a for a in range(1, N + 1) if a not in (c, d)]):
            o = (0, c, d) + p
            E.add([-E.g(*o[k:k + 4]) for k in range(N - 2)])
            cnt += 1
    r = E.s.solve()
    print("K_%d(%d) %s orders %d clauses %d: %s %.1fs" % (m, N, solver, cnt, E.nc, "SAT, fails" if r else "UNSAT, holds", time.time() - t0), flush=True)
    if r:
        prof = E.profile()
        print("  profile", prof, "\n  direct search for an order of this kind:", has_order(ranks(prof), N, m), flush=True)
