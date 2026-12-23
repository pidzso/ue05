# Proposition 10.3. Shares no code with tournament_search.py.
# usage: python tournament_search_second.py start n [n ...]   orders that start with 0; agent 1 has 2>3, 3>4, .., n-1>n (a tournament has a Hamiltonian path: no loss)
#        python tournament_search_second.py second n [n ..]   only the orders that start with 0,1 (control: a profile exists)
# A model is a profile with NO stable order of the asked kind; every model is printed and checked by direct enumeration.
import sys, itertools, time
from pysat.solvers import Solver

def run(n, pairs, name, fix=None):
    """pairs: set of ordered (second,third) allowed"""
    t = time.time(); var = {}; cnt = [0]
    def new(): cnt[0] += 1; return cnt[0]
    def pr(a, p, q):            # literal "a prefers p to q"
        if p < q:
            if (a, p, q) not in var: var[a, p, q] = new()
            return var[a, p, q]
        return -pr(a, q, p)
    S = Solver(name=name)
    if fix:                     # agent fix[0] ranks fix[1] in the listed order
        for p, q in zip(fix[1], fix[1][1:]): S.add_clause([pr(fix[0], p, q)])
    B = {}
    def bad(w, x, y, z):        # variable implying the window is bad
        k = min((w, x, y, z), (z, y, x, w))
        if k not in B:
            v = B[k] = new(); w, x, y, z = k
            S.add_clause([-v, pr(x, z, w)]); S.add_clause([-v, pr(y, w, z)])
        return B[k]
    no = 0
    for c, d in sorted(pairs):
        for rest in itertools.permutations([v for v in range(1, n) if v not in (c, d)]):
            o = (0, c, d)+rest; no += 1
            S.add_clause([bad(*o[i:i+4]) for i in range(n-3)])
    res = S.solve()
    out = "%-28s" % ("SAT (no such order)" if res else "UNSAT (always exists)")
    if res:
        M = set(l for l in S.get_model() if l > 0)
        def P(a, p, q):
            l = pr(a, p, q); return (l in M) if l > 0 else (-l not in M)
        Q = P; prof = {a: [(p, q) for p in range(n) for q in range(n) if len({a, p, q}) == 3 and P(a, p, q)] for a in range(1, n)}
        good = 0; allg = 0
        for o in itertools.permutations(range(1, n)):
            o = (0,)+o
            if not any(Q(o[i+1], o[i+3], o[i]) and Q(o[i+2], o[i], o[i+3]) for i in range(n-3)):
                allg += 1; good += (o[1], o[2]) in pairs
        out += " direct enumeration: %d of the asked orders stable, %d stable orders from 0; preferred pairs of the agents 1.. %s" % (good, allg, prof)
        assert good == 0
    return "%s  orders %d vars %d  %.1fs" % (out, no, cnt[0], time.time()-t)

mode = sys.argv[1]; name = "cadical195"
for n in map(int, sys.argv[2:]):
    pairs = set(itertools.permutations(range(1, n), 2)) if mode == "start" else {(1, b) for b in range(2, n)}
    print(mode, n, name, run(n, pairs, name, (1, list(range(2, n))) if mode == "start" else None), flush=True)
