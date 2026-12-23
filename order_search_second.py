# Is there a profile for which every order has a blocking pair? Shares no code with order_search.py and real_scores.py.
# usage: python order_search_second.py MODE n [n ...]
# MODE: path, cycle (adjacent swaps, non-negative scores), real (path, real scores, end swaps included), d2path, d2cycle (swaps at distance at most two)
# A profile that is found is turned into integer scores and all orders are tried directly with the utilities.
import sys,time,itertools as I
from pysat.solvers import Solver
def brute(mode,n,rk,sg=None):
    """count stable orders directly from integer scores (does not use the encoding)"""
    # scores: rank position -> integer; real mode: sign respected
    s=[[0]*n for _ in range(n)]
    for x in range(n):
        o=rk[x]  # best first
        m=len(o); neg=sum(1 for y in o if sg and not sg[x][y])
        for i,y in enumerate(o): s[x][y]=(m-neg-i) if i<m-neg else (m-neg-i-1)
        if sg: assert all((s[x][y]>0)==sg[x][y] for y in o)
    cyc=mode.endswith('cycle'); D=2 if mode.startswith('d2') else 1
    E=[(i,(i+1)%n) for i in range(n if cyc else n-1)]
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    pairs=set()
    for a in range(n):
        for b in nb[a]:
            pairs.add((min(a,b),max(a,b)))
            if D==2:
                for c in nb[b]:
                    if c!=a: pairs.add((min(a,c),max(a,c)))
    cnt=0
    for t in I.permutations(range(1,n)) if cyc else I.permutations(range(n)):
        p=(0,)+t if cyc else t
        ok=True
        for a,b in pairs:
            q=list(p); q[a],q[b]=q[b],q[a]
            x,y=p[a],p[b]
            if sum(s[x][q[c]] for c in nb[b])>sum(s[x][p[c]] for c in nb[a]) and sum(s[y][q[c]] for c in nb[a])>sum(s[y][p[c]] for c in nb[b]): ok=False;break
        cnt+=ok
    return cnt
def build(mode,n,S):
    cnt=[0]
    def new(): cnt[0]+=1; return cnt[0]
    P=[[[0]*n for _ in range(n)] for _ in range(n)]
    for x in range(n):
        for y,z in I.combinations([a for a in range(n) if a!=x],2): v=new();P[x][y][z]=v;P[x][z][y]=-v
        for y,z,t in I.permutations([a for a in range(n) if a!=x],3): S.add_clause([-P[x][y][z],-P[x][z][t],P[x][y][t]])
    for y in range(1,n-1): S.add_clause([P[0][y][y+1]])   # relabelling agents 1..n-1 : agent 0 ranks 1>2>...
    sg=None
    if mode=='real':
        sg=[[new() if x!=y else 0 for y in range(n)] for x in range(n)]
        for x in range(n):
            for y,z in I.permutations([a for a in range(n) if a!=x],2): S.add_clause([-P[x][y][z],-sg[x][z],sg[x][y]])
    B={}
    def bad(w,x,y,z):   # x: z>w and y: w>z
        k=(w,x,y,z); k2=(z,y,x,w)
        if k in B: return B[k]
        v=new(); B[k]=B[k2]=v
        S.add_clause([-v,P[x][z][w]]); S.add_clause([-v,P[y][w][z]]); return v
    En={}
    def end(a,b,c):   # a at the end gains c, b loses c
        k=(a,b,c)
        if k not in En:
            v=new(); En[k]=v; S.add_clause([-v,sg[a][c]]); S.add_clause([-v,-sg[b][c]])
        return En[k]
    m=0
    cyc=mode.endswith('cycle'); d2=mode.startswith('d2')
    if cyc: gen=((0,)+t for t in I.permutations(range(1,n)))
    else: gen=I.permutations(range(n))
    for p in gen:
        if cyc and p[1]>p[-1]: continue
        if not cyc and p[0]>p[-1]: continue
        c=[bad(*[p[(i+j)%n] for j in range(4)]) for i in range(n if cyc else n-3)]
        if d2: c+=[bad(p[i],p[(i+1)%n],p[(i+3)%n],p[(i+4)%n]) for i in range(n if cyc else n-4) if n>4]
        if mode=='real': c+=[end(p[0],p[1],p[2]),end(p[-1],p[-2],p[-3])]
        S.add_clause(c); m+=1
    return P,sg,m
if __name__=='__main__':
  mode=sys.argv[1]
  for n in map(int,sys.argv[2:]):
    t=time.time(); S=Solver(name='cadical195'); P,sg,m=build(mode,n,S)
    r=S.solve()
    out=f'{mode} n={n} orders={m} '
    if r:
        M=set(v for v in S.get_model() if v>0); val=lambda v:(v in M) if v>0 else (-v not in M)
        rk=[sorted([y for y in range(n) if y!=x],key=lambda y:-sum(val(P[x][y][z]) for z in range(n) if z not in(x,y))) for x in range(n)]
        sig=[[val(sg[x][y]) if x!=y else False for y in range(n)] for x in range(n)] if sg else None
        b=brute(mode,n,rk,sig)
        out+=f'SAT, instance without stable order; direct enumeration: stable orders: {b}; rankings {rk} positive scores {[[y for y in range(n) if sig[x][y]] for x in range(n)] if sig else "not used"}'
    else: out+='UNSAT: every profile has a stable order'
    print(out,f'{time.time()-t:.1f}s',flush=True)
