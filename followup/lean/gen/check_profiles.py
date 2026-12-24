"""Exact check of the two explicit profiles, by the utilities before and after the real exchange.
Reads the edges and the row of scores from Spider.lean and compares them with the construction
(centre with three legs of length two; scores f(y - x mod 7), f = 0,1,1,4,-1,-1,-4).
usage: python gen/check_profiles.py"""
import itertools, pathlib, re
src = (pathlib.Path(__file__).resolve().parent.parent / "Spider.lean").read_text(encoding="utf-8")

def blocks(N, s, p, u, v):
    q = list(p); q[u], q[v] = q[v], q[u]
    util = lambda a, x: sum(s[x][a[w]] for w in N[a.index(x)])
    return util(q, p[u]) > util(p, p[u]) and util(q, p[v]) > util(p, p[v])

def stable(E, s, n):
    """a list of all stable assignments"""
    N = [[b if a == v else a for a, b in E if v in (a, b)] for v in range(n)]
    return [p for p in map(list, itertools.permutations(range(n)))
            if not any(blocks(N, s, p, u, v) for u, v in E)]

circ = lambda f: [[f[(y - x) % len(f)] for y in range(len(f))] for x in range(len(f))]
E, k = [], 1
for _ in range(3):
    E += [(0, k), (k, k + 1)]; k += 2
f = [0, 1, 1, 4, -1, -1, -4]
E_src = [tuple(map(int, t)) for t in re.findall(r"\((\d), (\d)\)", re.search(r"spiderEdges : .*?:= \[(.*?)\]", src).group(1))]
f_src = [int(t) for t in re.search(r"def row : .*?!\[(.*?)\]", src).group(1).split(",")]
assert E_src == E and f_src == f, (E_src, f_src)
print("Spider.lean: edges and scores agree with the construction")
r = stable(E, circ(f), 7); print("spider, 7 seats: stable assignments", len(r)); assert not r
r = stable(E, circ([0, 1, 1, 4, -1, -1, 4]), 7); print("control, last score 4 instead of -4: stable assignments", len(r)); assert r
for n in range(3, 8):
    s = circ([0, 1] + [0] * (n - 3) + [-1]); star = [(0, i) for i in range(1, n)]
    r = stable(star, s, n); print("star,", n, "seats: stable assignments", len(r)); assert not r
r = stable([(0, 1), (0, 2), (0, 3)], circ([0, 1, 0, 0]), 4); print("control, star with 4 seats, no negative score: stable assignments", len(r)); assert r
