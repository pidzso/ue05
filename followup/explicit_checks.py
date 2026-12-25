"""Direct checks of the explicit objects of the paper; no solver, integers only. A swap is checked by exchanging the two agents and
computing their utilities again; every profile is checked with all n! assignments.
  table    Table 5 and the profile after Proposition 10.5 (data/spider_profiles.txt), with the bounds of Theorem 10.3 for D = 3, 4, 5,
           and the profile of Proposition 10.1 on the stars with 3 to 8 seats
  cycle    the twelve swaps of Example 5.2 (data/exchange_cycle.txt)
  trees    the tree with 25 seats of Example 4.9 with its greedy structure, and the tree with 19 seats of Corollary 3.2; both are
           compared with the trees that the two counting programs print
The data files are compared with the text of ue05-followup.tex. Lines that start with 'control' are changed instances, for which the
check must fail.
usage: python explicit_checks.py table|cycle|trees"""
import itertools, re, sys

tex = open('ue05-followup.tex', encoding='utf-8').read()
def part(begin, label):
    """the text of the last environment that begins before the label"""
    j = tex.index('\\label{%s}' % label); return tex[tex.rindex(begin, 0, j):j]
def lines(name): return [l.strip() for l in open('data/'+name) if l.strip() and not l.startswith('#')]

def neighbours(edges, n):
    N = [[] for _ in range(n)]
    for a, b in edges: N[a].append(b); N[b].append(a)
    return N
def blocks(N, s, p, u, v):
    """both agents have a larger utility after the exchange"""
    q = list(p); q[u], q[v] = q[v], q[u]
    U = lambda r, seat: sum(s[r[seat]][r[w]] for w in N[seat])
    return U(q, v) > U(p, u) and U(q, u) > U(p, v)
def count(edges, s):
    """(number of assignments, number of stable ones)"""
    n = len(s); N = neighbours(edges, n); total = stable = 0
    for p in itertools.permutations(range(n)):
        total += 1; stable += not any(blocks(N, s, p, u, v) for u, v in edges)
    return total, stable
def spider(legs):
    E = []; k = 1
    for l in legs:
        prev = 0
        for _ in range(l): E.append((prev, k)); prev = k; k += 1
    return E
def circulant(f): f = [0]+list(f); n = len(f); return [[f[(y-x) % n] for y in range(n)] for x in range(n)]

def table():
    P = [tuple(tuple(map(int, x.split(','))) for x in l.split(';')) for l in lines('spider_profiles.txt')]
    rows = re.findall(r'\$\d\$ & \$([\d,]+)\$ & \$([-\d,]+)\$', part('\\begin{tabular}', 'tab:spiders'))
    paper = {tuple(tuple(map(int, x.split(','))) for x in r) for r in rows}
    print('Table 5: rows in the paper', len(paper), 'equal to the data file:', paper == set(P[:8]))
    f = re.search(r'\$f\(1\),\\dots,f\(6\)=([-\d,]+)\$', tex).group(1)
    print('profile after Proposition 10.5 equal to the data file:', P[8:] == [((2, 2, 1, 1), tuple(map(int, f.split(','))))])
    best = {}
    for legs, f in P:
        E = spider(legs); n = len(f)+1; assert len(E) == n-1; D = max(len(legs), 2)
        total, c = count(E, circulant(f)); best[D] = max(best.get(D, 0), n) if c == 0 else best.get(D, 0)
        print('spider', *legs, '| seats', n, 'largest degree', D, '| f', *f, '| assignments', total, 'stable', c, flush=True)
        g = f[:-1]+(0,); total, c = count(E, circulant(g)); print('   control, last value 0: assignments', total, 'stable', c, flush=True)
    for D in (3, 4, 5): print('N*(%d) >= %d' % (D, best[D]+1))
    for n in range(3, 9):
        E = [(0, i) for i in range(1, n)]; f = [1]+[0]*(n-3)+[-1]
        print('star, seats', n, 'assignments %d stable %d' % count(E, circulant(f)), '| control, last value 0: assignments %d stable %d' % count(E, circulant(f[:-1]+[0])), flush=True)

def cycle():
    L = lines('exchange_cycle.txt'); pair = lambda x: tuple(map(int, x.split('-')))
    E = [pair(x) for x in L[0].split()[1:]]; F = {x: [] for x in range(10)}
    for l in L[1:-1]: a, b = l[8:].split(':'); F[int(a)] = [int(x) for x in b.split()]
    W = [pair(x) for x in L[-1].split()[1:]]
    fig = part('\\begin{figure}', 'fig:cycle')
    at = {a: int(b) for a, b in re.findall(r'\\node \((\w)\) at \([^)]*\) \{(\d)\}', fig)}
    drawn = {tuple(sorted((at[a], at[b]))) for a, b in re.findall(r'\((\w)\)--\((\w)\)', fig)}
    lists = {int(a): [int(x) for x in b.split(',')] for a, b in re.findall(r'\$(\d)\$ & \$([\d,]+)\$', fig)}
    print('Figure 3: edges', len(drawn), 'equal to the data file:', drawn == set(E))
    print('Figure 3: friendships', sum(map(len, lists.values())), 'equal to the data file:', lists == {x: f for x, f in F.items() if f})
    def run(F, show=False):
        s = [[int(y in F[x]) for y in range(10)] for x in range(10)]; N = neighbours(E, 10); p = list(range(10)); good = 0
        for u, v in W:
            b = (u, v) in E and blocks(N, s, p, u, v); good += b
            if show: print('swap on edge %d-%d, agents %d and %d, blocking:' % (u, v, p[u], p[v]), b)
            p[u], p[v] = p[v], p[u]
        return good, p == list(range(10))
    print('blocking swaps %d of 12, back at the first assignment: %s' % run(F, True))
    broken = sum(run({**F, x: [z for z in F[x] if z != y]})[0] < 12 for x in F for y in F[x])
    print('control, one friendship left out: some swap is no longer blocking for', broken, 'of', sum(map(len, F.values())), 'friendships')

def canon(N, v, p):
    k = sorted(canon(N, w, v) for w in N[v] if w != p); return '('+''.join(k)+')' if k else '.'
def same(N, text):
    """is the tree the one printed as nested brackets by a counting program? (the root of the text is one of the seats of N)"""
    def read(i):
        if text[i] == '.': return '.', i+1
        i += 1; k = []
        while text[i] != ')': c, i = read(i); k.append(c)
        return '('+''.join(sorted(k))+')', i+1
    return any(canon(N, v, None) == read(0)[0] for v in N)
def reduced(N):
    """J(T) as a dictionary of neighbour sets"""
    I = {v: {w for w in N[v] if len(N[w]) > 1} for v in N if len(N[v]) > 1}
    while True:
        x = next((v for v in I if len(I[v]) == 1 and len(I[next(iter(I[v]))]) <= 2), None)
        if x is None: return I
        for w in I.pop(x): I[w].discard(x)
def hypothesis(N, show=''):
    """the hypothesis of Theorem 3.1"""
    J = reduced(N); inner = lambda v: [w for w in J[v] if len(J[w]) > 1]
    cherry = lambda v: len(J[v]) == 3 and len(inner(v)) == 1
    wide = [v for v in J if len(J[v]) >= 4 and len(inner(v)) >= 2]
    if show:
        for v in wide: print(show, 'wide vertex', v, 'degree', len(J[v]), 'neighbours that are not leaves', len(inner(v)), 'cherries among them', sum(map(cherry, inner(v))))
    return not wide or len(wide) == 1 and all(len(J[v]) == 4 or len(inner(v)) == 2 and any(map(cherry, inner(v))) for v in wide)
def make(text):
    """'a:b,c d:e' - the children of a are b, c, and so on; seats that are not named before a colon are leaves"""
    N = {}
    for t in text.split():
        a, b = t.split(':')
        for c in b.split(','): N.setdefault(a, []).append(c); N.setdefault(c, []).append(a)
    return N

def trees():
    N = make("z:x,y1,y2,a1,a2 x:x0,x1,x2 x1:x3 x2:x4 y1:p1,s1 y2:p2,s2 p1:p1' p2:p2' p1':l1 p2':l2 s1:t1 s2:t2 a1:a1' a2:a2' a1':c1 a2':c2")
    n = len(N); inner = [v for v in N if len(N[v]) > 1]; par = {'z': None}; order = ['z']
    for v in order: order += [w for w in N[v] if w != par[v] and not par.update({w: v})]
    C = {v: [w for w in N[v] if w != par[v]] for v in N}; c = {v: len(C[v]) for v in N}
    print('Example 4.9: seats', n, 'edges', sum(map(len, N.values()))//2, 'inner seats', len(inner))
    print('  the tree printed for n = 25:', same(N, '(((.)(.).)(((.))(.))(((.))(.))((.))((.)))'), '| hypothesis of Theorem 3.1:', hypothesis(N, '  '))
    E = {'z': ['x', 'y2']}; Q = ['z', 'y1', 'p1', "p1'", 'a1', "a1'", 'a2', "a2'", 's1']
    D = {v: [w for w in C[v] if w not in E.get(v, [])] for v in Q}; d = {v: len(D[v]) for v in Q}
    below = lambda x: {x}.union(*map(below, C[x]))
    ok = all(par[v] is None or v in D[par[v]] for v in Q) and all(w in Q or c[w] == 0 for v in Q for w in D[v]); print('  Q is connected, and all inner seats of D(v) are processed:', ok)
    print('  the order of Q has parents before children:', all(par[v] is None or Q.index(par[v]) < Q.index(v) for v in Q))
    for x in E['z']:
        S = below(x) | {'z'}; print('  branch at', x, 'c =', c[x], '<= d(z) =', d['z'], c[x] <= d['z'], '| hypothesis of Theorem 3.1:', hypothesis({v: [w for w in N[v] if w in S] for v in S}))
    safe = lambda v, x: c[x] <= d[v]-1
    crit = [(v, x) for v in Q for x in D[v] if not safe(v, x)]
    print('  edges that are not safe:', *('%s-%s' % e for e in crit), '| all critical:', all(v != 'z' and c[x] >= c[v] and c[x] > 0 and v not in E and x not in E
          and all(safe(v, y) for y in D[v] if y != x) and Q.index(x) == Q.index(v)+1 for v, x in crit))
    s = [w for w in N['z'] if len(N[w]) > 1]; print('  z has', len(s), 'neighbours that are not leaves, of degree at most', max(len(N[w]) for w in s))
    for name, i in (('i(T)-2 =', len(inner)-2), ('control, i(T)-1 =', len(inner)-1)):
        res = []
        for u, x in crit: w = n-sum(d[v] for v in Q[:Q.index(x)]); res.append('w(%s) = %d, needed %d: %s' % (x, w, c[u]*i+1+c[x]-c[u], w-(c[x]-c[u]) >= c[u]*i+1))
        print('  condition (3) with', name, i, '|', '; '.join(res))
    N = make('z:a,b,c,d,e a:a1 b:b1 c:c1 d:d1 e:e1 d1:d2,d3 e1:e2,e3 d2:d4 d3:d5 e2:e4 e3:e5')
    print('Corollary 3.2: seats', len(N), '| the tree printed for n = 19:', same(N, '((((.)(.)))(((.)(.)))(.)(.)(.))')); print('  hypothesis of Theorem 3.1:', hypothesis(N, '  '))
    N = make('z:a,b,c,d,e a:a1 b:b1 c:c1 d:d2,d3 e:e1 e1:e2,e3 d2:d4 d3:d5 e2:e4 e3:e5')
    print('  control, one path to a cherry shortened, seats', len(N)); print('  hypothesis of Theorem 3.1:', hypothesis(N, '  '))

{'table': table, 'cycle': cycle, 'trees': trees}[sys.argv[1]]()
