"""Proposition 10.5, first program: scores -1, 0, 1. For every tree with n seats: is there a profile without a stable assignment?
A constraint solver (CP-SAT) gets integer variables for the scores and all assignments from the beginning, one for each class under the
automorphisms of the tree. A gain is a linear inequality between sums of scores. The agents are ordered by the sums of their scores,
which loses nothing, since the agents can be renamed. A profile that is found is checked by exchanging the agents of every edge in all
n! assignments and computing the utilities again.
usage: python signed_scores.py n [n ...]"""
import itertools, sys, time
import networkx as nx
from ortools.sat.python import cp_model

def name(T):
    """'star', 'path', the legs of a spider, or the edges"""
    n = len(T); big = [v for v in T if T.degree(v) > 2]
    if not big: return 'path'
    if T.degree(big[0]) == n-1: return 'star'
    if len(big) > 1: return 'edges ' + ' '.join('%d-%d' % tuple(sorted(e)) for e in sorted(T.edges))
    H = T.copy(); H.remove_node(big[0])
    return 'spider ' + ','.join(map(str, sorted((len(c) for c in nx.connected_components(H)), reverse=True)))

def stable(T, s, p):
    """no exchange along an edge raises both utilities"""
    U = lambda q, v: sum(s[q[v]][q[w]] for w in T[v])
    for u, v in T.edges:
        q = list(p); q[u], q[v] = q[v], q[u]
        if U(q, v) > U(p, u) and U(q, u) > U(p, v): return False
    return True

def decide(T):
    n = len(T); m = cp_model.CpModel(); gains = {}; number = 0
    s = {(x, y): m.new_int_var(-1, 1, '') for x in range(n) for y in range(n) if x != y}
    def gain(x, new, old):
        """implies that x prefers the agents in new to the agents in old"""
        k = (x, new, old)
        if k not in gains:
            gains[k] = m.new_bool_var('')
            m.add(sum(s[x, y] for y in new)-sum(s[x, y] for y in old) >= 1).only_enforce_if(gains[k])
        return gains[k]
    aut = list(nx.isomorphism.GraphMatcher(T, T).isomorphisms_iter())
    for p in itertools.permutations(range(n)):
        if min(tuple(p[a[v]] for v in range(n)) for a in aut) != p: continue
        number += 1; clause = []
        for u, v in T.edges:
            A = tuple(sorted(p[w] for w in T[u] if w != v)); B = tuple(sorted(p[w] for w in T[v] if w != u))
            b = m.new_bool_var('')
            m.add_implication(b, gain(p[u], B, A)); m.add_implication(b, gain(p[v], A, B)); clause.append(b)
        m.add_bool_or(clause)
    total = [sum(s[x, y] for y in range(n) if y != x) for x in range(n)]
    for x in range(n-1): m.add(total[x] <= total[x+1])
    S = cp_model.CpSolver(); S.parameters.num_workers = 1
    r = S.solve(m)
    if r == cp_model.INFEASIBLE: return number, None
    assert r in (cp_model.OPTIMAL, cp_model.FEASIBLE), S.status_name(r)
    return number, [[S.value(s[x, y]) if x != y else 0 for y in range(n)] for x in range(n)]

for n in map(int, sys.argv[1:]):
    fail = []; trees = list(nx.nonisomorphic_trees(n))
    for T in trees:
        t0 = time.time(); number, s = decide(T); head = 'n %d %s: assignments %d' % (n, name(T), number)
        if s is None: print(head, 'every profile has a stable assignment', '%.1f s' % (time.time()-t0), flush=True)
        else:
            fail.append(name(T)); c = sum(stable(T, s, p) for p in itertools.permutations(range(n)))
            print(head, 'PROFILE', s, 'direct enumeration: stable assignments: %d' % c, '%.1f s' % (time.time()-t0), flush=True)
    print('n %d trees %d, with a profile without a stable assignment: %s' % (n, len(trees), '; '.join(fail)), flush=True)
