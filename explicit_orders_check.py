"""Two explicit constructions of the paper, checked window by window without a solver.
usage: python explicit_orders_check.py

Lemma 7.2, for a homogeneous set of k unplaced agents 0..k-1 with L > H (the other direction is the same after a flip).
The order s',p1,p2,p3, then the agents above p3 increasing, then the agents below p3 (without p1,p2) decreasing, where p1,p2 agree on {s',p3}.
p3 is the second largest of a set M of at least 7 agents, so at least 5 agents are below it and at least one is above it. All choices are tried:
lambda and eta, p3, p1 < p2 < p3, and the common opinion of p1 and p2 on {s',p3}. Every M and every choice of p1,p2 in the proof is among them.
Not checked: the windows that contain an agent before s' (they are good by the definition of a state), and that such p1,p2 exist (pigeonhole).
Controls: p1 and p2 disagree on {s',p3}; the agents below p3 in increasing order. Both must give bad windows.

Theorem 10.1, stable orders: in the profile D_m the order r,0,1,..,2m and, for every residue i, the order i,i+1,..,i-1,r.
Control: the second half of the first order reversed. It must have a bad window."""
import itertools as I


def bad_windows(seq, prefers):
    """number of windows (w,x,y,z) in which x prefers z to w and y prefers w to z"""
    return sum(prefers(x, z, w) and prefers(y, w, z) for w, x, y, z in zip(seq, seq[1:], seq[2:], seq[3:]))


def finish(k, disagree=False, increasing=False):
    """(orders with a bad window, orders tried)"""
    fail = tried = 0
    for lam, eta in I.product((0, 1), repeat=2):
        def key(x, t):  # the smaller key is preferred by x: lower agents first, then higher ones
            return (0, -t if lam else t) if t < x else (1, -t if eta else t)
        for p3 in range(5, k - 1):
            for p1, p2 in I.combinations(range(p3), 2):
                for o in (0, 1):
                    likes = {p1: o, p2: 1 - o if disagree else o}  # 1: prefers p3 to s'

                    def prefers(x, a, b):
                        if a == "s": return not likes[x]
                        if b == "s": return bool(likes[x])
                        return key(x, a) < key(x, b)
                    below = [t for t in range(p3) if t not in (p1, p2)]
                    seq = ["s", p1, p2, p3] + list(range(p3 + 1, k)) + (below if increasing else below[::-1])
                    assert sorted(seq[1:]) == list(range(k))
                    tried += 1; fail += bad_windows(seq, prefers) > 0
    return fail, tried


def residues(m):
    """(orders with a bad window, orders tried, bad windows of the control)"""
    n = 2 * m + 1
    rank = {i: {a: k for k, a in enumerate([(i + d) % n for d in range(m, 0, -1)] + ["r"] + [(i - d) % n for d in range(1, m + 1)])} for i in range(n)}
    prefers = lambda x, a, b: rank[x][a] < rank[x][b]  # r is never an inner agent, so its ranking is not needed
    orders = [["r"] + list(range(n))] + [[(i + k) % n for k in range(n)] + ["r"] for i in range(n)]
    assert all(len(set(s)) == n + 1 for s in orders) and len({s[0] for s in orders}) == n + 1
    return sum(bad_windows(s, prefers) > 0 for s in orders), len(orders), bad_windows(["r"] + list(range(m)) + list(range(n - 1, m - 1, -1)), prefers)


for k in range(7, 15):
    print("Lemma 7.2, unplaced agents", k, "failing/total", finish(k), " controls: p1,p2 disagree", finish(k, disagree=True), " lower agents increasing", finish(k, increasing=True))
for m in range(2, 21):
    f, t, c = residues(m)
    print("Theorem 10.1, D_m, m =", m, "failing/total", (f, t), " control (second half reversed), bad windows:", c)
