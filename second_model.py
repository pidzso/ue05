# Module of direct_shapes_second.py, step_search_second.py and start_search.py; shares no code with sat_model.py.
# Agents: 0=s, 1..N. Preference literal pr(i,a,b): i prefers a to b.
import itertools as I
from pysat.solvers import Solver

class Base:
    def __init__(s,N,solver):
        s.N=N; s.S=Solver(name=solver); s.nv=0; s.nc=0; s.P={}; s.Gd={}
        for i in range(1,N+1):
            o=[a for a in range(N+1) if a!=i]
            for a,b in I.combinations(o,2): s.P[i,a,b]=s.new()
            for a,b,c in I.combinations(o,3):
                x,y,z=s.P[i,a,b],s.P[i,b,c],s.P[i,a,c]
                s.add([-x,-y,z]); s.add([x,y,-z])
    def new(s): s.nv+=1; return s.nv
    def add(s,c): s.nc+=1; s.S.add_clause(c)
    def pr(s,i,a,b): return s.P[i,a,b] if a<b else -s.P[i,b,a]
    def good(s,w,x,y,z):
        "literal implied by: the window (w,x,y,z) is good, i.e. x: w>z or y: z>w"
        key=(w,x,y,z) if w<z else (z,y,x,w)
        if key not in s.Gd:
            v=s.Gd[key]=s.new(); w,x,y,z=key
            s.add([-s.pr(x,w,z),v]); s.add([-s.pr(y,z,w),v])
        return s.Gd[key]
    def profile(s):
        mod=set(l for l in s.S.get_model() if l>0); R={}
        for i in range(1,s.N+1):
            o=[a for a in range(s.N+1) if a!=i]
            t=lambda a,b:(s.pr(i,a,b) in mod) if s.pr(i,a,b)>0 else (-s.pr(i,a,b) not in mod)
            R[i]=sorted(o,key=lambda a:-sum(t(a,b) for b in o if b!=a))
        return R

# direct side, reads only the profile (dict agent -> list best first)
def rk(p): return {i:{a:k for k,a in enumerate(L)} for i,L in p.items()}
def isgood(R,w,x,y,z): return R[x][w]<R[x][z] or R[y][z]<R[y][w]
def order(R,N,D,E):
    "a stable order 0,d,e,... by depth first search, or None"
    def rec(o,rest):
        if not rest: return o
        for a in rest:
            if len(o)==1 and a not in D or len(o)==2 and a not in E: continue
            if len(o)>=3 and not isgood(R,o[-3],o[-2],o[-1],a): continue
            r=rec(o+[a],[b for b in rest if b!=a])
            if r: return r
    return rec([0],list(range(1,N+1)))
def usable(R,N,D0,E0,facts):
    "a good prefix 0,p1..pl whose D,E contain a listed pattern (subsets tried one by one, without the count of Lemma 6.2)"
    for l in sorted(facts,reverse=True):
        for p in I.permutations(range(1,N+1),N-l):
            if p[0] not in D0 or p[1] not in E0: continue
            q=(0,)+p
            if not all(isgood(R,*q[k:k+4]) for k in range(len(q)-3)): continue
            w,x,v=q[-3:]; rest=[a for a in range(1,N+1) if a not in p]
            D={d for d in rest if isgood(R,w,x,v,d)}; E={e for e in rest if R[v][x]<R[v][e]}
            for (a,b,r) in facts[l]:
                for C in I.combinations(D&E,r):
                    for A in I.combinations(D-set(C),a):
                        if len(E-set(C)-set(A))>=b: return p,(a,b,r)
    return None
def rnd(N,rng):
    p={}
    for i in range(1,N+1): L=[a for a in range(N+1) if a!=i]; rng.shuffle(L); p[i]=L
    return p
def parse(t):
    "8:0.0.3,7:0.0.3/1.2.2 -> {8:[(0,0,3)],7:[..]}"
    return {int(a.split(':')[0]):[tuple(map(int,b.split('.'))) for b in a.split(':')[1].split('/')] for a in t.split(',')}
def shape(p,q,r):
    "agents 1..r in both, then p in D only, then q in E only"
    return set(range(1,r+p+1)), set(range(1,r+1))|set(range(r+p+1,r+p+q+1))
