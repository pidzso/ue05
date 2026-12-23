# Proposition 9.2(b): trees, non-negative scores, adjacent swaps. Shares no code with tree_search.py. The variables are the rankings and, for sets A,B, a variable that
# implies consequences of s(B)>s(A). A solution of the formula is tested with a linear program and exact enumeration of all assignments; if the inequalities
# it needs have no common solution, this is checked with exact fractions and the solution is excluded.
# usage: python tree_search_second.py n [n ...]  (all trees on n vertices)  |  python tree_search_second.py control
import sys,time,itertools as I,networkx as nx
from fractions import Fraction as F
from pysat.solvers import Solver
import numpy as np
from scipy.optimize import linprog
def gains(G,u,v,p):
    """swap across edge uv: agent at u trades A=N(u)-v for B=N(v)-u"""
    A=frozenset(p[w] for w in G[u] if w!=v); B=frozenset(p[w] for w in G[v] if w!=u)
    return (p[u],A,B),(p[v],B,A)
def possible(A,B): return len(B)>0
def orders(G,n):
    from networkx.algorithms.isomorphism import GraphMatcher
    aut=[tuple(m[i] for i in range(n)) for m in GraphMatcher(G,G).isomorphisms_iter()]
    for p in I.permutations(range(n)):
        if all(p<=tuple(p[a[i]] for i in range(n)) for a in aut): yield p
def run(G,n,lim):
    t0=time.time(); S=Solver(name='cadical195'); c=[0]
    def new(): c[0]+=1; return c[0]
    P=[[[0]*n for _ in range(n)] for _ in range(n)]
    for x in range(n):
        O=[a for a in range(n) if a!=x]
        for y,z in I.combinations(O,2): v=new();P[x][y][z]=v;P[x][z][y]=-v
        for y,z,t in I.permutations(O,3): S.add_clause([-P[x][y][z],-P[x][z][t],P[x][y][t]])
    for y in range(1,n-1): S.add_clause([P[0][y][y+1]])
    Gv={}
    def g(x,A,B):     # implies s_x(B)>s_x(A)
        if len(A)==1 and len(B)==1: (a,),(b,)=A,B; return P[x][b][a]
        k=(x,A,B)
        if k not in Gv:
            v=new(); Gv[k]=v
            if (x,B,A) in Gv: S.add_clause([-v,-Gv[(x,B,A)]])
            if len(B)<=len(A):          # B must not be dominated: no injection B->A into better agents
                for im in I.permutations(sorted(A),len(B)):
                    S.add_clause([-v]+[P[x][b][a] for b,a in zip(sorted(B),im)])
        return Gv[k]
    BL={}; m=0
    leaf={v for v in G if G.degree(v)==1}; E=[(u,v) for u,v in G.edges if u not in leaf and v not in leaf]
    for p in orders(G,n):
        cl=[]
        for u,v in E:
            a,b=gains(G,u,v,p); k=frozenset((a,b))
            if k not in BL:
                w=new(); BL[k]=w; S.add_clause([-w,g(*a)]); S.add_clause([-w,g(*b)])
            cl.append(BL[k])
        S.add_clause(cl); m+=1
    cuts=0
    while True:
        if time.time()-t0>lim: return 'TIMEOUT',m,cuts,time.time()-t0
        if not S.solve(): return 'always stable (UNSAT)',m,cuts,time.time()-t0
        M=set(v for v in S.get_model() if v>0); T=lambda v:(v in M) if v>0 else (-v not in M)
        sc={}; good=True
        for x in range(n):
            O=[a for a in range(n) if a!=x]; o=sorted(O,key=lambda y:-sum(T(P[x][y][z]) for z in O if z!=y))
            # variables d_i>=0 gaps (score of o[i] = sum of d_j, j>=i); constraints s(B)-s(A)>=1 for true g, gaps >=1
            rows=[];lits=[]
            for (xx,A,B),v in Gv.items():
                if xx==x and T(v): rows.append([sum(1 for b in B if o.index(b)<=j)-sum(1 for a in A if o.index(a)<=j) for j in range(n-1)]); lits.append(v)
            if not rows: sc[x]={y:n-i for i,y in enumerate(o)}; continue
            R=np.array(rows,float)
            r=linprog(np.ones(n-1),A_ub=-R,b_ub=-np.ones(len(rows)),bounds=[(1e-3,None)]*(n-1),method='highs')
            if r.status==0:
                d=[F(float(q)).limit_denominator(10**6) for q in r.x]
                if all(sum(F(a)*b for a,b in zip(row,d))>0 for row in rows): sc[x]={y:sum(d[i:]) for i,y in enumerate(o)}; continue
            # infeasible: exists y>=0, y!=0, y^T R <=0 componentwise. find a sparse one, verify exactly
            q=linprog(np.ones(len(rows)),A_ub=R.T,b_ub=np.zeros(n-1),A_eq=np.ones((1,len(rows))),b_eq=[1],method='highs-ds')
            assert q.status==0
            y=[F(float(a)).limit_denominator(1000) for a in q.x]; sup=[i for i,a in enumerate(y) if a>0]
            assert sup and all(sum(y[i]*rows[i][j] for i in sup)<=0 for j in range(n-1)),'core not exact'
            # clause: in ranking o these g cannot hold together. keep only the needed part of the ranking: adjacent comparisons of o
            S.add_clause([-lits[i] for i in sup]+[-P[x][o[i]][o[i+1]] for i in range(n-2)]); cuts+=1; good=False
        if good:
            cnt=0
            for p in I.permutations(range(n)):
                ok=True
                for u,v in G.edges:
                    (i,A,B),(j,_,_)=gains(G,u,v,p)
                    f=lambda q:sum(sc[i][k] for k in q); h=lambda q:sum(sc[j][k] for k in q)
                    if f(B)>f(A) and h(A)>h(B): ok=False;break
                cnt+=ok
            return f'INSTANCE WITHOUT stable assignment, direct enumeration: stable assignments {cnt}, scores { {x:{y:str(q) for y,q in sc[x].items()} for x in sc} }',m,cuts,time.time()-t0
if sys.argv[1]=='control':
    for nm,G in (('C5',nx.cycle_graph(5)),('C6',nx.cycle_graph(6)),('K33',nx.complete_bipartite_graph(3,3)),('K23',nx.complete_bipartite_graph(2,3))): print(nm,*run(G,len(G),600)[:3],flush=True)
else:
  for n in map(int,sys.argv[1:]):
    k=[0,0,0]
    for G in nx.nonisomorphic_trees(n):
        k[0]+=1
        G=nx.convert_node_labels_to_integers(G); d=sorted((G.degree(v) for v in G),reverse=True)
        nl=[(u,v) for u,v in G.edges if G.degree(u)>1 and G.degree(v)>1]
        if len(nl)<=1: k[1]+=1; print('n',n,'degrees',d,'covered by Proposition 9.2(a)'); continue
        r=run(G,n,900); k[2]+='UNSAT' in r[0]; print('n',n,'degrees',d,'edges',list(G.edges),r[0],'assignments',r[1],'cuts',r[2],f'{r[3]:.1f}s',flush=True)
    print(f'trees on {n} vertices: {k[0]}, covered by (a): {k[1]}, decided UNSAT: {k[2]}')
