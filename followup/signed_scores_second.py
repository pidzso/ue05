"""Proposition 10.5, second program: scores -1, 0, 1. For every tree with n seats: is there a profile without a stable assignment?
A satisfiability solver gets two variables for each score ('is 1', 'is -1') and all assignments from the beginning, one for each class
under the automorphisms of the tree. An inequality between sums of scores is translated into clauses. A profile that is found is checked
with all n! assignments by a separate routine. Shares no code with signed_scores.py.
usage: python signed_scores_second.py n [n ...]"""
import itertools as I, sys, time
import networkx as nx
from pysat.solvers import Solver

def count_stable(T, s):
    n = len(T); E = list(T.edges()); N = {v: set(T[v]) for v in T}; c = 0
    for p in I.permutations(range(n)):
        for u, v in E:
            x, y = p[u], p[v]
            A = [p[w] for w in N[u] if w != v]; B = [p[w] for w in N[v] if w != u]
            if sum(s[x][a] for a in B) > sum(s[x][a] for a in A) and sum(s[y][a] for a in A) > sum(s[y][a] for a in B): break
        else: c += 1
    return c

def legs(T):
    """the legs of a tree with at most one seat of degree at least 3, seen from a seat of largest degree"""
    c = max(T, key=T.degree); L = []
    for v in T[c]:
        k = 1; p = c
        while T.degree(v) == 2: p, v = v, next(w for w in T[v] if w != p); k += 1
        if T.degree(v) > 2: return ''
        L.append(k)
    return 'legs '+','.join(map(str, sorted(L, reverse=True)))

def run(T):
    n = len(T); top = 0; cl = []; P, M = {}, {}
    for x, y in I.permutations(range(n), 2):
        top += 2; P[x, y], M[x, y] = top-1, top; cl.append([-P[x, y], -M[x, y]])
    G = {}
    def gain(x, plus, minus):
        """literal that implies s_x(plus) - s_x(minus) >= 1"""
        nonlocal top
        k = (x, plus, minus)
        if k in G: return G[k]
        top += 1; g = G[k] = top
        # signed terms: (literal 'the term is +1', literal 'the term is -1')
        tm = [(P[x, y], M[x, y]) for y in plus]+[(M[x, y], P[x, y]) for y in minus]; m = len(tm)
        # if the terms in D are -1, at least |D|+1 of the others are +1: among any m-2|D| of the others one is +1
        for d in range(m+1):
            for D in I.combinations(range(m), d):
                o = [i for i in range(m) if i not in D]; r = len(o)-d
                if r <= 0: cl.append([-g]+[-tm[i][1] for i in D]); continue
                for S in I.combinations(o, r): cl.append([-g]+[-tm[i][1] for i in D]+[tm[i][0] for i in S])
        return g
    N = {v: sorted(T[v]) for v in T}; E = list(T.edges())
    aut = [tuple(m[i] for i in range(n)) for m in nx.isomorphism.GraphMatcher(T, T).isomorphisms_iter()]
    ed = {}; k = 0
    for p in I.permutations(range(n)):
        if any(tuple(p[a[i]] for i in range(n)) < p for a in aut): continue
        k += 1; c = []
        for u, v in E:
            x, y = p[u], p[v]
            A = tuple(sorted(p[w] for w in N[u] if w != v)); B = tuple(sorted(p[w] for w in N[v] if w != u))
            key = min((x, A, y, B), (y, B, x, A))
            if key not in ed:
                top += 1; ed[key] = top; g1, g2 = gain(key[0], key[3], key[1]), gain(key[2], key[1], key[3])
                cl += [[-ed[key], g1], [-ed[key], g2]]
            c.append(ed[key])
        cl.append(c)
    t0 = time.time()
    with Solver(name='cadical153', bootstrap_with=cl) as s:
        r = s.solve(); tm = '%.1f s' % (time.time()-t0)
        assert r is not None
        if not r: return 'UNSAT: every profile has a stable assignment', k, tm, False
        m = set(x for x in s.get_model() if x > 0)
    sc = [[0 if x == y else (P[x, y] in m)-(M[x, y] in m) for y in range(n)] for x in range(n)]
    return 'SAT: profile %s direct enumeration: stable assignments: %d' % (sc, count_stable(T, sc)), k, tm, True

for n in map(int, sys.argv[1:]):
    bad = []; trees = list(nx.nonisomorphic_trees(n))
    for T in trees:
        r, k, tm, sat = run(T); shape = legs(T)
        print('n', n, 'edges', *('%d-%d' % e for e in sorted(T.edges())), shape, 'assignments', k, r, tm, flush=True)
        if sat: bad.append(shape)
    print('n', n, 'trees', len(trees), 'with a profile without a stable assignment:', len(bad), '|', *bad, flush=True)
