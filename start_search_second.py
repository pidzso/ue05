# T(18) and T(19) (lines 6 and 7 of Table 2): T(N+1) from K_t(N-l) for the listed l. Shares no code with start_search.py. All N agents are candidates for p1,p2.
# usage: python start_search_second.py solver N l:t,l:t,.. [test]      a profile must have, for every good prefix of length l, at most t-1 unplaced agents in D&E.
# For l>=4 the agents placed before the last three are not excluded but allowed for: at least t+(l-3) agents of D&E of the tail (w,x,v) leave t. So the
# formula asks less of a profile than the true condition does, and UNSAT is a proof.
# test: fixed profiles; the formula must have a solution exactly when the direct search finds no usable prefix
from importlib import import_module; import sys,time,itertools as I,random
M=import_module("row_split_second")
class G(M.F):
    def __init__(s,N,th):
        s.N=s.m=N; s.nv,s.C,s.P,s.G=0,[],{},{}; V=range(1,N+1); P=s.P
        for i in V:
            o=[a for a in range(N+1) if a!=i]
            for a,b in I.combinations(o,2): s.nv+=1; P[i,a,b]=s.nv; P[i,b,a]=-s.nv
            for a,b,c in I.combinations(o,3): s.C+=[[-P[i,a,b],-P[i,b,c],-P[i,c,a]],[-P[i,b,a],-P[i,c,b],-P[i,a,c]]]
        def z(w,x,v,d):
            t=s.new(); s.C+=[[-P[v,x,d],-P[x,w,d],t],[-P[v,x,d],-P[v,d,w],t]]; return t
        need={l:t+max(0,l-3) for l,t in th.items()}
        if 2 in th:
            for x,v in I.permutations(V,2): s.C.append([-s.counter([z(0,x,v,d) for d in V if d not in(x,v)],need[2])[need[2]]])
        top=max([need[l] for l in th if l>2],default=0)
        if not top: return
        for w,x,v in I.permutations(V,3):
            k=s.counter([z(w,x,v,d) for d in V if d not in(w,x,v)],top); o=[a for a in V if a not in(w,x,v)]; g=s.good
            if 3 in th: s.C.append([-k[need[3]],-g(0,w,x,v)])
            if 4 in th: s.C+=[[-k[need[4]],-g(0,p,w,x),-g(p,w,x,v)] for p in o]
            if 5 in th: s.C+=[[-k[need[5]],-g(0,q,p,w),-g(q,p,w,x),-g(p,w,x,v)] for q,p in I.permutations(o,2)]
def plain(R,N,th):
    r={i:{a:k for k,a in enumerate(L)} for i,L in R.items()}; ok=lambda w,x,y,z: not(r[x][z]<r[x][w] and r[y][w]<r[y][z])
    de={(w,x,v):sum(d not in(w,x,v) and r[v][x]<r[v][d] and ok(w,x,v,d) for d in range(1,N+1)) for w in range(N+1) for x in range(1,N+1) for v in range(1,N+1) if len({w,x,v})==3}
    for l,t in th.items():
        for p in I.permutations(range(1,N+1),l):
            q=(0,)+p
            if de[q[-3:]]>=t+max(0,l-3) and all(ok(*q[i:i+4]) for i in range(l-2)): return p
if __name__=="__main__":
    solver,N=sys.argv[1],int(sys.argv[2]); th={int(x.split(':')[0]):int(x.split(':')[1]) for x in sys.argv[3].split(',')}; t0=time.time(); f=G(N,th)
    S=M.Solver(name=solver,bootstrap_with=f.C); sym=[f.P[1,a,a+1] for a in range(2,N)]
    if "test" in sys.argv:
        rng=random.Random(4); tab={}
        for it in range(200):
            if it%5==0:
                if S.solve(assumptions=[v if rng.random()<.5 else -v for v in rng.sample([f.P[k] for k in f.P if k[1]<k[2]],3)]): R=f.profile(S.get_model())
            else: i=rng.randint(1,N); a=rng.randrange(N-1); R[i][a],R[i][a+1]=R[i][a+1],R[i][a]
            rk={i:{a:k for k,a in enumerate(L)} for i,L in R.items()}
            k=S.solve(assumptions=[v for (i,a,b),v in f.P.items() if rk[i][a]<rk[i][b]]),plain(R,N,th) is None; tab[k]=tab.get(k,0)+1
        print("test",N,th,"(formula sat, direct none)",tab,"AGREE" if all(a==b for a,b in tab) else "DISAGREE",flush=True); sys.exit()
    sat=S.solve(assumptions=sym); print("start on %d agents, N=%d"%(N+1,N),th,solver,"clauses",len(f.C),"SAT, profile %s; direct search, usable prefix: %s"%(f.profile(S.get_model()),plain(f.profile(S.get_model()),N,th)) if sat else "UNSAT: any agent can start","%.0fs"%(time.time()-t0),flush=True)
