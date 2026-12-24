"""Proposition 10.6, second program: scores 0, 1, 3. For every tree with n seats: has every profile a stable assignment?
The solver (CaDiCaL) proposes a profile, all assignments (for n >= 9 first random samples, then all) are evaluated with integer arrays, and
for up to 20 of the stable ones the clause 'one of its edges blocks' is added, until the formula has no solution. The formula also says
that no exchange of the names of two agents makes the table of scores lexicographically smaller, which loses nothing. Edges at a leaf
never block for scores >= 0 (Lemma 2.1) and are left out. Shares no code with scores_013.py.
usage: python scores_013_second.py trees n [n ...]
       python scores_013_second.py control        seat graphs and scores for which a profile without a stable assignment exists"""
import itertools, random, sys, time
import networkx as nx, numpy as np
from pysat.solvers import Solver

class Formula:
    """clauses about integer variables; a variable is (values, literals), literals[i] says 'at least values[i+1]'"""
    def __init__(self):
        self.s = Solver(name='cadical153'); self.n = 0; self.gains = {}; self.points = {}; self.pairs = {}
    def new(self):
        self.n += 1; return self.n
    def variable(self, values):
        l = [self.new() for _ in values[1:]]
        for a, b in zip(l, l[1:]): self.s.add_clause([-b, a])
        return tuple(values), tuple(l)
    def maximal(self, sig):
        """maximal points of {sum of sign * value <= 0}, as tuples of indices"""
        if sig not in self.points:
            out = []
            for pt in itertools.product(*(range(len(v)) for v, _ in sig)):
                total = sum(e*v[i] for (v, e), i in zip(sig, pt))
                if total <= 0 and not any(0 <= i+e < len(v) and total+e*(v[i+e]-v[i]) <= 0 for (v, e), i in zip(sig, pt)): out.append(pt)
            self.points[sig] = out
        return self.points[sig]
    def gain(self, terms):
        """literal that implies: the sum of sign * variable is at least 1; None if this is impossible"""
        key = tuple(sorted(terms))
        if key not in self.gains:
            sig = tuple((x[0], e) for x, e in key)
            if sum(max(e*v for v in values) for values, e in sig) <= 0: self.gains[key] = None
            else:
                g = self.gains[key] = self.new()
                for pt in self.maximal(sig):
                    c = [-g]
                    for (x, e), i in zip(key, pt):
                        if e > 0 and i+1 < len(x[0]): c.append(x[1][i])
                        if e < 0 and i > 0: c.append(-x[1][i-1])
                    self.s.add_clause(c)
        return self.gains[key]
    def both(self, a, b):
        if a is None or b is None: return None
        k = (min(a, b), max(a, b))
        if k not in self.pairs:
            self.pairs[k] = self.new(); self.s.add_clause([-self.pairs[k], a]); self.s.add_clause([-self.pairs[k], b])
        return self.pairs[k]
    def not_larger(self, x, y):
        """the vector x of literals is lexicographically at most y"""
        prev = []                           # negation of 'equal so far'
        for a, b in zip(x, y):
            if a == b: continue
            self.s.add_clause(prev+[-a, b]); e = self.new()
            self.s.add_clause(prev+[-a, -b, e]); self.s.add_clause(prev+[a, b, e]); prev = [-e]

class Instance:
    def __init__(self, G, values, inner_only=True):
        self.n = n = len(G); self.nb = [sorted(G[v]) for v in range(n)]; self.F = Formula()
        self.E = [e for e in G.edges() if not inner_only or min(len(self.nb[e[0]]), len(self.nb[e[1]])) > 1]
        self.f = {(x, y): self.F.variable(values) for x in range(n) for y in range(n) if x != y}
        for a in range(n):
            for b in range(a+1, n):
                to = {a: b, b: a}; keys = [(x, y, k) for x, y in self.f for k in range(len(values)-1)]
                self.F.not_larger([self.f[x, y][1][k] for x, y, k in keys], [self.f[to.get(x, x), to.get(y, y)][1][k] for x, y, k in keys])
        twins = {}                          # seats with the same neighbours: their agents are taken in increasing order
        for v in range(n): twins.setdefault(tuple(self.nb[v]), []).append(v)
        self.twins = [c for c in twins.values() if len(c) > 1]
    def wants(self, p, u, v):
        x = p[u]
        return self.F.gain([(self.f[x, p[w]], 1) for w in self.nb[v] if w != u]+[(self.f[x, p[w]], -1) for w in self.nb[u] if w != v])
    def add(self, p):
        c = [self.F.both(self.wants(p, u, v), self.wants(p, v, u)) for u, v in self.E]
        self.F.s.add_clause([x for x in c if x is not None])
    def profile(self):
        true = set(x for x in self.F.s.get_model() if x > 0); S = np.zeros((self.n, self.n), dtype=np.int64)
        for (x, y), (values, l) in self.f.items(): S[x, y] = values[sum(1 for a in l if a in true)]
        return S
    def assignments(self):
        P = np.array(list(itertools.permutations(range(self.n))), dtype=np.int8)
        for c in self.twins:
            for a, b in zip(c, c[1:]): P = P[P[:, a] < P[:, b]]
        return P

def stable_rows(E, nb, P, S):
    """which rows of P (agents by seat) have no blocking edge"""
    ok = np.ones(len(P), dtype=bool)
    for u, v in E:
        p = P[:, u]; q = P[:, v]; gp = np.zeros(len(P), dtype=np.int64); gq = gp.copy()
        for w in nb[v]:
            if w != u: gp += S[p, P[:, w]]; gq -= S[q, P[:, w]]
        for w in nb[u]:
            if w != v: gp -= S[p, P[:, w]]; gq += S[q, P[:, w]]
        ok &= ~((gp > 0) & (gq > 0))
    return ok

def decide(G, values, inner_only=True):
    J = Instance(G, values, inner_only); n = J.n; t0 = time.time(); number = profiles = 0
    rnd = random.Random(1); rng = np.random.default_rng(7); allP = J.assignments() if n <= 8 else None
    while J.E:
        r = J.F.s.solve(); assert r is not None
        if not r: break
        S = J.profile(); profiles += 1; idx = []
        if n >= 9:
            for size in (200, 5000, 200000):
                P = np.argsort(rng.random((size, n)), axis=1).astype(np.int8); idx = np.flatnonzero(stable_rows(J.E, J.nb, P, S))
                if len(idx): break
        if len(idx) == 0:
            if allP is None: allP = J.assignments()
            P = allP; idx = np.flatnonzero(stable_rows(J.E, J.nb, P, S))
        if len(idx) == 0:
            Q = np.array(list(itertools.permutations(range(n))), dtype=np.int8)
            return 'SAT, profile %s direct enumeration, all edges: stable assignments: %d' % (S.tolist(), stable_rows(list(G.edges()), J.nb, Q, S).sum())
        for k in rnd.sample(list(idx), min(20, len(idx))): J.add([int(x) for x in P[k]]); number += 1
    return 'UNSAT, every profile has a stable assignment (profiles %d, assignments %d, %.1f s)' % (profiles, number, time.time()-t0)

if sys.argv[1] == 'control':
    print('cycle with 4 seats, scores 0,1,3:', decide(nx.cycle_graph(4), (0, 1, 3)))
    print('cycle with 5 seats, scores 0,1,3:', decide(nx.cycle_graph(5), (0, 1, 3)))
    print('star with 4 seats, scores -1,0,1:', decide(nx.star_graph(3), (-1, 0, 1), False))
else:
    for n in map(int, sys.argv[2:]):
        good = 0; trees = list(nx.nonisomorphic_trees(n))
        for k, T in enumerate(trees):
            r = decide(nx.convert_node_labels_to_integers(T), (0, 1, 3)); good += r.startswith('UNSAT')
            print('n', n, 'tree', k, 'degrees', *sorted((d for _, d in T.degree()), reverse=True), r, flush=True)
        print('n %d trees %d, every profile has a stable assignment: %d' % (n, len(trees), good), flush=True)
