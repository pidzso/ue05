"""Proposition 10.6, first program: scores 0, 1, 3. For every tree with n seats: has every profile a stable assignment?
The solver (Glucose) proposes a profile, a backtracking search finds up to 25 stable assignments for it, and for each of them the clause
'one of its edges blocks' is added, until the formula has no solution. A profile for which the search finds nothing is printed and checked
by exchanging the agents of every edge in all n! assignments. Edges at a leaf never block for scores >= 0 (Lemma 2.1) and are left out;
so nothing has to be decided for the star.
usage: python scores_013.py trees n [n ...]
       python scores_013.py graph 0-1,1-2,... 0,1,2      control: one seat graph, given by its edges, and the values of the scores"""
import itertools, random, sys, time
import networkx as nx
from pysat.solvers import Solver

def decide(edges, W, batch=25):
    """W: the values of the scores, ascending, the first one is 0"""
    random.seed(7); G = nx.Graph(edges); n = len(G); t0 = time.time(); L = len(W); assert W[0] == 0
    E = []       # edges at which both gains can be positive, with the neighbours that differ after the exchange
    for u, v in G.edges():
        A = [x for x in G[u] if x != v and x not in G[v]]; B = [x for x in G[v] if x != u and x not in G[u]]
        if A and B: E.append((u, v, A, B))
    s = Solver(name='glucose4'); nv = 0; ge = {}          # ge[i,j,c]: the score of i for j is at least W[c]
    for i in range(n):
        for j in range(n):
            if i != j:
                for c in range(1, L): nv += 1; ge[i, j, c] = nv
                for c in range(1, L-1): s.add_clause([-ge[i, j, c+1], ge[i, j, c]])
    los = {}
    def losing(a, b):
        """extremal level vectors x (length a), y (length b) with sum W[y] <= sum W[x]: x as low, y as high as possible"""
        if (a, b) in los: return los[a, b]
        S = {(x, y) for x in itertools.product(range(L), repeat=a) for y in itertools.product(range(L), repeat=b)
             if sum(W[t] for t in y) <= sum(W[t] for t in x)}
        low = lambda x, y: any(x[i] > 0 and (x[:i]+(x[i]-1,)+x[i+1:], y) in S for i in range(a))
        high = lambda x, y: any(y[i] < L-1 and (x, y[:i]+(y[i]+1,)+y[i+1:]) in S for i in range(b))
        los[a, b] = [(x, y) for x, y in S if not low(x, y) and not high(x, y)]; return los[a, b]
    gains = {}; blocks = {}
    def gain(i, A, B):
        """literal that implies that the scores of i for B have a larger sum than those for A"""
        nonlocal nv
        if (i, A, B) not in gains:
            nv += 1; gains[i, A, B] = nv
            for x, y in losing(len(A), len(B)):
                s.add_clause([-gains[i, A, B]]+[-ge[i, a, x[t]] for t, a in enumerate(A) if x[t] > 0]
                             + [ge[i, b, y[t]+1] for t, b in enumerate(B) if y[t] < L-1])
        return gains[i, A, B]
    order = list(nx.bfs_tree(G, nx.center(G)[0])); pos = {v: i for i, v in enumerate(order)}; ready = [[] for _ in range(n)]
    for e in E: ready[max(pos[x] for x in [e[0], e[1]]+e[2]+e[3])].append(e)
    def search(d, most):
        res = []; p = [None]*n; used = [False]*n
        def rec(t):
            if t == n: res.append(p[:]); return len(res) >= most
            c = [a for a in range(n) if not used[a]]; random.shuffle(c)
            for a in c:
                p[order[t]] = a; ok = True
                for x, y, A, B in ready[t]:
                    di = d[p[x]]; dj = d[p[y]]
                    if sum(di[p[z]] for z in B) > sum(di[p[z]] for z in A) and sum(dj[p[z]] for z in A) > sum(dj[p[z]] for z in B): ok = False; break
                if ok:
                    used[a] = True
                    if rec(t+1): return True
                    used[a] = False
            return False
        rec(0); return res
    profiles = number = 0
    while E:
        r = s.solve(); assert r is not None
        if not r: break
        profiles += 1; M = set(x for x in s.get_model() if x > 0)
        d = [[W[sum(1 for c in range(1, L) if ge[i, j, c] in M)] if i != j else 0 for j in range(n)] for i in range(n)]
        found = search(d, batch)
        if not found: return 'PROFILE %s direct enumeration: stable assignments: %d' % (d, count_stable(G, d))
        for p in found:
            cl = []
            for u, v, A, B in E:
                a = tuple(sorted(p[x] for x in A)); b = tuple(sorted(p[x] for x in B))
                key = (p[u], p[v], a, b) if p[u] < p[v] else (p[v], p[u], b, a)
                if key not in blocks:
                    x = gain(key[0], key[2], key[3]); y = gain(key[1], key[3], key[2]); nv += 1; blocks[key] = nv
                    s.add_clause([-nv, x]); s.add_clause([-nv, y])
                cl.append(blocks[key])
            s.add_clause(cl); number += 1
    return 'every profile has a stable assignment (profiles %d, assignments %d, %.1f s)' % (profiles, number, time.time()-t0)

def count_stable(G, s):
    n = len(G); U = lambda q, v: sum(s[q[v]][q[w]] for w in G[v]); c = 0
    for p in itertools.permutations(range(n)):
        for u, v in G.edges:
            q = list(p); q[u], q[v] = q[v], q[u]
            if U(q, v) > U(p, u) and U(q, u) > U(p, v): break
        else: c += 1
    return c

if sys.argv[1] == 'graph':
    print('scores', sys.argv[3], 'graph', sys.argv[2], decide([tuple(map(int, e.split('-'))) for e in sys.argv[2].split(',')], list(map(int, sys.argv[3].split(',')))))
else:
    for n in map(int, sys.argv[2:]):
        good = 0; trees = list(nx.nonisomorphic_trees(n))
        for T in trees:
            r = decide(sorted(T.edges()), [0, 1, 3]); good += r.startswith('every')
            print('n', n, 'tree', *('%d-%d' % tuple(sorted(e)) for e in sorted(T.edges())), r, flush=True)
        print('n %d trees %d, every profile has a stable assignment: %d' % (n, len(trees), good), flush=True)
