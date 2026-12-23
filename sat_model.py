"""Module of direct_K.py, direct_shapes.py, step_search.py, step_search_cases.py and row_split.py.
Agents 0..n-1. pref(i,j,k) is the literal "i prefers j to k"; blk(w,x,y,z) is a literal that implies that the window
(w,x,y,z) is bad, i.e. x prefers z to w and y prefers w to z. The rankings are made transitive by clauses for all triples."""
import itertools
from pysat.solvers import Solver
class M:
    def __init__(s,n,solver="cadical153"):
        s.n=n; s.vid={}; s.s=Solver(name=solver)
        for i in range(n):
            o=[a for a in range(n) if a!=i]
            for a,b,c in itertools.permutations(o,3): s.s.add_clause([-s.pref(i,a,b),-s.pref(i,b,c),s.pref(i,a,c)])
    def var(s,k):
        if k not in s.vid: s.vid[k]=len(s.vid)+1
        return s.vid[k]
    def pref(s,i,j,k): return s.var(("p",i,j,k)) if j<k else -s.var(("p",i,k,j))
    def blk(s,w,x,y,z):
        if (z,y,x,w)<(w,x,y,z): w,x,y,z=z,y,x,w
        new=("b",w,x,y,z) not in s.vid
        v=s.var(("b",w,x,y,z))
        if new:
            s.s.add_clause([-v,s.pref(x,z,w)]); s.s.add_clause([-v,s.pref(y,w,z)])
        return v
    def unstable(s,p): s.s.add_clause([s.blk(*p[k:k+4]) for k in range(len(p)-3)])
    def solve(s):
        r=s.s.solve()
        if r: s.m=set(s.s.get_model())
        return r
    def rankings(s):
        "the rankings of the agents 1..n-1 in the solution found, best first (the ranking of agent 0 plays no role)"
        R={}
        for i in range(1,s.n):
            o=[a for a in range(s.n) if a!=i]
            R[i]=sorted(o,key=lambda j:-sum(1 for k in o if k!=j and s.pref(i,j,k) in s.m))
        return R
# direct side: reads only the printed rankings
def positions(R): return {i:{a:k for k,a in enumerate(l)} for i,l in R.items()}
def good(p,w,x,y,z): return not(p[x][z]<p[x][w] and p[y][w]<p[y][z])
def show(R):
    for i in sorted(R): print("  ",i,":",*R[i])
