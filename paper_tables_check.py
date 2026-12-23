"""Reads the tables, matrices and figure coordinates of the paper from ue05.tex and checks them by direct enumeration, without a solver.
Every check has a control (a changed profile or a wrong rule) for which the result must be different.
usage: python paper_tables_check.py"""
import re, itertools as I, sys
TEX = open("ue05.tex", encoding="utf8").read()
P = I.permutations


def bad(px, py, w, z):  # px(a,b): x prefers a to b
    return px(z, w) and py(w, z)


# ---------- homogeneous opinions: numbers = index; bits lam, eta, top ('L' or 'H'); optional r, rho, rl (r above lower), rh (r above higher)
def hom(lam, eta, top, extra=None):
    def pref(x, a, b):
        if extra and 'r' in (x, a, b):
            rho, rl, rh = extra
            if x == 'r':
                return (a > b) == bool(rho)
            if a == 'r':
                return bool(rl if b < x else rh)
            if b == 'r':
                return not (rl if a < x else rh)
        if a < x and b < x:
            return (a > b) == bool(lam)
        if a > x and b > x:
            return (a > b) == bool(eta)
        return (a < x) == (top == 'L')
    return pref


def windows_bad(seq, pref):
    return [k for k in range(len(seq) - 3) if pref(seq[k + 1], seq[k + 3], seq[k]) and pref(seq[k + 2], seq[k], seq[k + 3])]


# ---------- Lemma 3.5 with M members off U placed between members of U (index e_i = 10 i; others in between)
def insertion():
    words = {'H1': [1, 4, 'r', 2, 3], 'H2': [1, 4, 'r', 3, 6, 2, 7, 5], 'L1': [3, 1, 'r', 2, 4], 'L2': [3, 1, 6, 2, 5, 'r', 4, 7]}
    def rule(lam, eta, top, rho):
        if (lam, eta) == (0, 0) or (lam == 1 and rho == 1): return 'H1'
        if lam == 1: return 'L1'
        return 'H2' if top == 'H' else 'L2'
    def run(force=None):
        fails = 0; tot = 0
        for lam, eta, top, rho, rl, rh in I.product((0, 1), (0, 1), 'LH', (0, 1), (0, 1), (0, 1)):
            nm = force or rule(lam, eta, top, rho); w = words[nm]
            for between in (0, 1, 3):  # extra members of M between consecutive e's
                U = [10 * i for i in range(1, 12)]
                M = sorted(set(U) | {u + d for u in [0] + U for d in range(1, between + 1)} | {-3, -2, -1, 200, 201, 202})
                k = len(w) - 1
                if nm[0] == 'H': blk = [10 * (4 + j) if j != 'r' else 'r' for j in w]
                else: blk = [10 * j if j != 'r' else 'r' for j in w]
                rest = [m for m in M if m not in blk]
                if nm[0] == 'H': c = rest.index(10) + 1
                else: c = rest.index(110)
                seq = rest[:c] + blk + rest[c:]
                assert seq[:3] == M[:3] and seq[-3:] == M[-3:] and len(seq) == len(M) + 1
                base = hom(lam, eta, top, (rho, rl, rh)); tot += 1; Us = set(U)
                # opinions involving r are only guaranteed inside U: treat others adversarially
                def pr(x, a, b, base=base):
                    return base(x, a, b)
                bw = 0
                for q in range(len(seq) - 3):
                    a, x, y, z = seq[q:q + 4]
                    res = []
                    for (v, g, h) in ((x, z, a), (y, a, z)):
                        if 'r' in (v, g, h):
                            oth = [t for t in (v, g, h) if t != 'r']
                            if all(t in Us for t in oth): res.append({base(v, g, h)})
                            elif v != 'r' and v in Us:
                                t = [t for t in (g, h) if t != 'r'][0]
                                side = [u for u in U if u < v] if t < v else [u for u in U if u > v]
                                # t between two members of U on the same side: monotone ranking fixes it
                                if side and min(side) <= t <= max(side): res.append({base(v, g, h)})
                                else: res.append({True, False})
                            else: res.append({True, False})
                        else: res.append({base(v, g, h)})
                    if True in res[0] and True in res[1]: bw += 1
                fails += bw > 0
        return fails, tot
    print("Lemma 3.5: failing/total", run(), " controls (one word everywhere):", {n: run(n) for n in words})
    # figure coordinates
    f = re.search(r"H1/0/0/(.*?)\{\s*\n\\begin\{scope\}", TEX, re.S).group(0)
    for nm in words:
        body = re.search(nm + r"/[-\d]+/[-\d]+/\{(.*?)\}/(\d+)/(\d+)", f)
        pts = [tuple(map(int, t.split('/'))) for t in body.group(1).split(',')]; rx = int(body.group(2)); ln = int(body.group(3))
        w = words[nm]; k = len(w) - 1
        if nm[0] == 'H': vals = [1, 2, 3] + [3 + j if j != 'r' else None for j in w]; vals = [1, 2, 3] + [None if j == 'r' else j + 6 for j in w] + [4, 5, 6]
        else: vals = [k + 1, k + 2, k + 3] + [None if j == 'r' else j for j in w] + [k + 4, k + 5, k + 6]
        exp = [(i + 1, v) for i, v in enumerate(vals) if v is not None]
        print("  figure 2", nm, "exact" if exp == pts and rx == vals.index(None) + 1 and ln == len(vals) else ("DIFF", exp, pts, rx, ln))


# ---------- Lemma 3.4
def transition():
    orders = list(P('LHO')); fails = tot = ctrl = 0
    for (o1, w1, l1, e1), (o2, w2, l2, e2) in I.product(list(I.product(orders, (0, 1), (0, 1), (0, 1))), repeat=2):
        def pref(x, a, b):
            s, i = x; o, w, l, e = (o1, w1, l1, e1) if s == 1 else (o2, w2, l2, e2)
            cl = lambda t: 'O' if t[0] != s else ('L' if t[1] < i else 'H')
            ca, cb = cl(a), cl(b)
            if ca != cb: return o.index(ca) < o.index(cb)
            return (a[1] > b[1]) == bool({'O': w, 'L': l, 'H': e}[ca])
        desc = o2.index('L') < o2.index('H')
        M2 = [(2, i) for i in (range(12, 0, -1) if desc else range(1, 13))]
        v, w, x = (1, 3), (1, 6), (1, 8); b1, b2, b3 = M2[4:7]
        case1 = o1.index('L') < o1.index('O') or o2[0] != 'O'
        if case1: seq = [(1, 1), (1, 2), v, w, x, b1, b2, b3] + M2[7:]
        else:
            y = (1, 10) if w2 else (1, 4); c = (2, 12) if w1 else (2, 1)
            assert c not in (b1, b2, b3)
            seq = [(1, 1), (1, 2), v, w, x, c, y, b1, b2, b3] + [m for m in M2[7:] if m != c]
        tot += 1; fails += bool(windows_bad(seq, pref))
        s1 = [(1, 1), (1, 2), v, w, x, b1, b2, b3] + M2[7:]; ctrl += bool(windows_bad(s1, pref))
    print("Lemma 3.4 (M_1 increasing): failing/total", fails, tot, " control, Case 1 everywhere:", ctrl)


# ---------- Lemma 5.1 and Figure 3
def gadget():
    fig = re.search(r"\\foreach \\dx/\\cap/\\py/\\la/\\lb/\\lc in \{(.*?)\{\s*\n\\begin\{scope\}", TEX, re.S).group(1)
    pan = re.findall(r"\d+/\{(\$.*?\$)\}/(\d+)/\{(.*?)\}/\{(.*?)\}/\{(.*?)\}", fig)
    for cap, py, *legs in pan:
        L = [[int(t.split('/')[1]) for t in l.split(',')] for l in legs]; p = int(py)
        allowed = {'$\\eta=0$': [(0, 0), (1, 0)], '$\\lambda=0,\\ \\eta=1$': [(0, 1)], '$\\lambda=\\eta=1$': [(1, 1)]}[cap]
        out = {}
        for lam, eta in I.product((0, 1), repeat=2):
            pr = hom(lam, eta, 'L')
            star = all(any(pr(p, L[j][0], L[i][1]) for j in range(3) if j != i) for i in range(3))
            win = all(not windows_bad([p] + l, pr) for l in L); out[lam, eta] = star and win
        print("  figure 3", cap, "ok where claimed:", all(out[t] for t in allowed), " elsewhere:", {t: v for t, v in out.items() if t not in allowed}, "distinct", len({p, *sum(L, [])}) == 13)


# ---------- explicit profiles
def ranks(prof):
    return {i: {a: k for k, a in enumerate(r)} for i, r in prof.items()}


def isbad(R, w, x, y, z): return R[x][z] < R[x][w] and R[y][w] < R[y][z]


def cycles():
    for n, body in re.findall(r"^\$(\d)\$&\$([\d\\ ]+)\$\\\\$", TEX, re.M):
        n = int(n); rows = body.replace('\\', ' ').split(); prof = {i: [int(c) for c in r] for i, r in enumerate(rows)}
        assert len(rows) == n and all(sorted(r + [i]) == list(range(n)) for i, r in prof.items())
        def count(prof):
            R = ranks(prof); st = 0
            for q in P(range(1, n)):
                s = (0,) + q; s = s + s[:3]
                st += not any(isbad(R, *s[k:k + 4]) for k in range(n))
            return st
        alt = {i: list(r) for i, r in prof.items()}; alt[1] = alt[1][::-1]
        print("  Table 4 n =", n, "rankings", rows)
        print("  Table 4 n =", n, "stable cyclic orders:", count(prof), " control (agent 1 reversed):", count(alt))


def real():
    for m in re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", TEX, re.S):
        S = [[0 if c.strip() == '\\cdot' else int(c) for c in r.split('&')] for r in m.split('\\\\')]; n = len(S)
        def count(S):
            st = 0
            for p in P(range(n)):
                u = lambda q, a: sum(S[a][q[k]] for k in (q.index(a) - 1, q.index(a) + 1) if 0 <= k < n)
                ok = True
                for k in range(n - 1):
                    q = list(p); q[k], q[k + 1] = q[k + 1], q[k]
                    if u(q, p[k]) > u(p, p[k]) and u(q, p[k + 1]) > u(p, p[k + 1]): ok = False; break
                st += ok
            return st
        print("  scores n =", n, S)
        print("  scores n =", n, "stable:", count(S), " control (absolute values):", count([[abs(x) for x in r] for r in S]))


def h12():
    prof = {}
    for a, b in re.findall(r"\$(\d+)\$&\$([\d,s]+)\$", TEX): prof[int(a)] = [0 if t == 's' else int(t) for t in b.split(',')]
    assert len(prof) == 12 and all(sorted(r + [i]) == list(range(13)) for i, r in prof.items())
    def mx(prof):
        R = ranks(prof); R[0] = {}; best = 0; cnt = 0
        for l in (2, 3, 4):
            for ab in P(range(1, 6), 2):
                for t in P([c for c in range(1, 13) if c not in ab], l - 2):
                    s = (0,) + ab + t; cnt += 1
                    if any(isbad(R, *s[k:k + 4]) for k in range(l - 2)): continue
                    w, x, y = s[-3:]
                    best = max(best, sum(1 for d in range(1, 13) if d not in s and not isbad(R, w, x, y, d) and R[y][x] < R[y][d]))
        return best, cnt
    alt = dict(prof); alt[1] = alt[1][::-1]
    for i in range(1, 13): print("  Table 3 agent", i, prof[i])
    print("  Table 3: max |D&E|, sequences", mx(prof), " control:", mx(alt))


def d2():
    C = dict(A=0, B=1, C=2); tot = []
    for ns, sizes, ra, rb, rc in re.findall(r"^\$([\d,]+)\$&((?:\$\(\d,\d,\d\)\$(?:, )?)+)&\$(.*?)\$;\\quad \$(.*?)\$;\\quad \$(.*?)\$\\\\", TEX, re.M):
        rk = [[t.index(c) for c in 'ABC'] for t in ([y.strip() for y in x.split('\\succ')] for x in (ra, rb, rc))]
        for n, sz in zip(ns.split(','), re.findall(r"\((\d),(\d),(\d)\)", sizes)):
            n = int(n); sz = list(map(int, sz)); assert sum(sz) == n
            def count(rk, dist2=True):
                bd = lambda w, x, y, z: rk[x][z] < rk[x][w] and rk[y][w] < rk[y][z]
                cnt = 0
                def rec(s, left):
                    nonlocal cnt
                    k = len(s)
                    if k >= 4 and bd(*s[-4:]): return
                    if dist2 and k >= 5 and bd(s[-5], s[-4], s[-2], s[-1]): return
                    if k == n:
                        t = s + s[:4]
                        if any(bd(*t[i:i + 4]) for i in range(n)): return
                        if dist2 and any(bd(t[i], t[i + 1], t[i + 3], t[i + 4]) for i in range(n)): return
                        cnt += 1; return
                    for c in range(3):
                        if left[c]: left[c] -= 1; rec(s + [c], left); left[c] += 1
                l = sz[:]; l[0] -= 1; rec([0], l); return cnt
            tot.append((n, count(rk), count(rk, False))); print('  Table 5 n =', n, 'class sizes', sz, 'ranks of the classes', rk)
    print("  Table 5 (n, stable at distance two, control: stable for adjacent swaps):", tot)


def dm():
    for m in range(2, 6):
        n = 2 * m + 1; prof = {i: [(i + d) % n for d in range(m, 0, -1)] + ['r'] + [(i - d) % n for d in range(1, m + 1)] for i in range(n)}
        R = ranks(prof); best = None; R['r'] = {}
        layer = [('r',)]
        while best is None:
            new = []
            for s in layer:
                for a in range(n):
                    if a in s: continue
                    t = s + (a,)
                    if len(t) >= 4 and isbad(R, *t[-4:]): continue
                    out = [y for y in range(n) if y not in t]
                    if out and all(R[a][s[-1]] < R[a][y] for y in out) and (len(t) < 3 or not any(isbad(R, *t[-3:], y) for y in out)): best = len(t)
                    if len(t) == 2 and a: continue  # rotation: first residue 0
                    new.append(t)
            layer = new
        print("  D_m, m =", m, "shortest closing prefix", best, "claimed", m + 3)


def wn():
    for n in range(2, 6):
        z = list(range(1, n + 1)); prof = {i: z[i:] + ['B', 'A', 'C'] + z[:i - 1] + ['s'] for i in z}
        prof['A'] = z + ['s', 'C', 'B']; prof['B'] = ['A', 'C', 's'] + z; prof['C'] = z + ['s', 'A', 'B']
        def free(prof):
            R = ranks(prof); allA = z + ['A', 'B', 'C']; f = 0; cnt = 0
            st = [('s',) + ab for ab in P('ABC', 2)]
            while st:
                s = st.pop(); un = [a for a in allA if a not in s]
                if len(un) < 2: continue
                cnt += 1; fol = [d for d in un if not isbad(R, *s[-3:], d)]
                for d, e in I.combinations(fol, 2): f += (not isbad(R, *s[-2:], d, e)) and (not isbad(R, *s[-2:], e, d))
                st += [s + (d,) for d in fol]
            so = ['s', 'A', 'B', 'C'] + z
            return f, cnt, not any(isbad(R, *so[k:k + 4]) for k in range(len(so) - 3))
        alt = dict(prof); alt['B'] = alt['B'][::-1]
        print("  W_n, n =", n, "(free pairs, good prefixes, order stable)", free(prof), " control:", free(alt)[0])


def cases70():
    seen = set()
    for a, b, c in I.product(range(8), repeat=3):
        d = 7 - a - b - c
        if d < 0: continue
        # columns on rows (2,3): 11,10,01,00 = a,b,c,d ; row 1 all ones
        seen.add((a, max(b, c), min(b, c), d))
    print("K_7(14): row patterns", len(seen))


def fourset():
    # max number of good orderings of a 4-set that has at least one bad ordering
    ag = range(4); best = 0; mn = 24
    for pr in I.product(*[list(P([a for a in ag if a != i])) for i in ag]):
        R = {i: {a: k for k, a in enumerate(r)} for i, r in enumerate(pr)}
        g = sum(not isbad(R, *o) for o in P(ag)); mn = min(mn, g)
        if g < 24: best = max(best, g)
    print("4 agents: most good orderings when one is bad", best, " least", mn)


for f in (insertion, transition, gadget, cycles, real, h12, d2, dm, wn, cases70, fourset): f(); sys.stdout.flush()
