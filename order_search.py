"""Is there a profile of strict rankings on n agents for which every order on the cycle (or on the path) has a blocking pair,
for swaps of adjacent agents (distance 1) or of agents at distance one or two (distance 2), non-negative scores?
Adjacent agents x,y in w,x,y,z block if x prefers z to w and y prefers w to z; at distance two, in w,x,m,y,z, the condition is the same.
One clause per order up to reversal (on the cycle agent 0 is first); the variable b(w,x,y,z) implies the two preferences; the rankings are made
transitive by clauses; the agents 1..n-1 are numbered by the ranking of agent 0.
A profile that is found is printed, and all orders are tried directly.
usage: python order_search.py cycle|path distance n [n ...]"""
import sys,time,itertools
from pysat.solvers import Solver
mode,dist=sys.argv[1],int(sys.argv[2]); assert mode in('cycle','path') and dist in(1,2)
def windows(p,n):
    "the quadruples (w,x,y,z) to be judged in the order p"
    q=p+p[:4] if mode=='cycle' else p
    W=[q[k:k+4] for k in range(n if mode=='cycle' else n-3)]
    if dist==2: W+=[(q[k],q[k+1],q[k+3],q[k+4]) for k in range(n if mode=='cycle' else n-4)]
    return W
for n in map(int,sys.argv[3:]):
    assert dist==1 or n>=5
    t0=time.time(); s=Solver(name='cadical153'); P={}; c=0
    for i in range(n):
        for j,k in itertools.combinations([a for a in range(n) if a!=i],2):
            c+=1; P[i,j,k]=c; P[i,k,j]=-c
    for i in range(n):
        for a,b,d in itertools.permutations([a for a in range(n) if a!=i],3):
            if a<b and a<d: s.add_clause([-P[i,a,b],-P[i,b,d],-P[i,d,a]])
    for j in range(1,n):
        for k in range(j+1,n): s.add_clause([P[0,j,k]])
    B={}
    for w,x,y,z in itertools.permutations(range(n),4):
        if x<y:
            c+=1; B[w,x,y,z]=B[z,y,x,w]=c
            s.add_clause([-c,P[x,z,w]]); s.add_clause([-c,P[y,w,z]])
    cnt=0
    for p in ((0,)+q for q in itertools.permutations(range(1,n))) if mode=='cycle' else itertools.permutations(range(n)):
        if (p[1] if mode=='cycle' else p[0])>p[-1]: continue
        s.add_clause([B[w] for w in windows(p,n)]); cnt+=1
    r=s.solve()
    print(f"{mode} distance {dist} n={n} orders={cnt}","SAT: profile without stable order" if r else "UNSAT: every profile has a stable order",f"{time.time()-t0:.1f}s",flush=True)
    if r:
        m=s.get_model(); T=lambda l:(m[abs(l)-1]>0)==(l>0); pr=[]
        for i in range(n):
            o=[a for a in range(n) if a!=i]
            pr.append(sorted(o,key=lambda j:-sum(1 for k in o if k!=j and T(P[i,j,k]))))
        print("  rankings",pr)
        pos=[{j:r.index(j) for j in r} for r in pr]; st=0
        for p in ((0,)+q for q in itertools.permutations(range(1,n))) if mode=='cycle' else itertools.permutations(range(n)):
            st+=not any(pos[x][z]<pos[x][w] and pos[y][w]<pos[y][z] for w,x,y,z in windows(p,n))
        print("  direct enumeration: stable orders:",st,flush=True)
