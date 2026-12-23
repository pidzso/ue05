# A search of Table 2 for a goal K_m(N): is there a profile on N agents and s=0 with no usable prefix? The conditions on D and E are written out by listing all
# subsets of the sizes in question. The search is split into the cases j=N-m,..,0 (the number of agents outside S that agent 1 ranks above s).
# usage: python step_search_second.py solver N m facts [j=8,7,.. | nosplit] [test k]      facts as 8:0.0.3,7:0.0.3/1.2.2 (known shapes for 8 and 7 unplaced agents)
# test k: k fixed profiles; the formula must have a solution exactly when the direct search finds no usable prefix
from importlib import import_module; import sys,time,itertools as I,random
L=import_module("second_model")
def build(N,m,facts,solver,sym=True):
    B=L.Base(N,solver); V=range(1,N+1); S=range(1,m+1); pr=B.pr
    if sym:
        for a in range(2,m): B.add([pr(1,a,a+1)])
        for a in range(m+1,N): B.add([pr(1,a,a+1)])
        for o in range(m+1,N+1):
            for a in V:
                if a!=o: B.add([pr(o,a,0)])
    Q={}
    def both(w,x,v,d):
        if (w,x,v,d) not in Q:
            z=Q[w,x,v,d]=B.new(); B.add([-B.good(w,x,v,d),-pr(v,x,d),z])
        return Q[w,x,v,d]
    for M,pats in facts.items():
        l=N-M
        for p in I.permutations(V,l):
            if p[0]>m or p[1]>m: continue
            q=(0,)+p; w,x,v=q[-3:]; rest=[a for a in V if a not in p]
            pre=[-B.good(*q[k:k+4]) for k in range(len(q)-3)]
            for (a,b,r) in pats:
                for C in I.combinations(rest,r):
                    c0=pre+[-both(w,x,v,d) for d in C]; r1=[y for y in rest if y not in C]
                    for A in I.combinations(r1,a):
                        c1=c0+[-B.good(w,x,v,d) for d in A]
                        for F in I.combinations([y for y in r1 if y not in A],b):
                            B.add(c1+[-pr(v,x,e) for e in F])
    return B
def case(B,N,m,j):
    "agent 1 has exactly j outsiders above s, every other member of S at most j"
    out=range(m+1,N+1); act=B.new()
    for t,o in enumerate(out): B.add([-act,B.pr(1,o,0) if t<j else B.pr(1,0,o)])
    for i in range(2,m+1):
        for T in I.combinations(out,j+1): B.add([-act]+[-B.pr(i,o,0) for o in T])
    return act
if __name__=="__main__":
    solver,N,m=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); facts=L.parse(sys.argv[4]); t0=time.time(); S=set(range(1,m+1))
    if "test" in sys.argv:
        # fixed profiles: the formula must be satisfiable exactly when the direct search finds no usable prefix
        B=build(N,m,facts,solver,False); rng=random.Random(5); tab={}; k=int(sys.argv[-1]); cur=None
        for it in range(k):
            if it%4==0:
                B.S.solve(assumptions=[v if rng.random()<.5 else -v for v in rng.sample(list(B.P.values()),6)])
                try: P=B.profile()
                except TypeError: P=L.rnd(N,rng)
            elif it%4==3: P=L.rnd(N,rng)
            else:
                i=rng.randint(1,N); a,b=rng.sample(range(N),2); P[i][a],P[i][b]=P[i][b],P[i][a]
            R=L.rk(P); sat=B.S.solve(assumptions=[v if R[i][a]<R[i][b] else -v for (i,a,b),v in B.P.items()])
            u=L.usable(R,N,S,S,facts); key=(sat,u is None); tab[key]=tab.get(key,0)+1
        print("test N=%d m=%d %s: (formula sat, direct none) -> %s %s"%(N,m,sys.argv[4],tab,"AGREE" if all(a==b for a,b in tab) else "DISAGREE"),flush=True); sys.exit()
    B=build(N,m,facts,solver,"nosym" not in sys.argv); print("K_%d(%d) from %s %s vars=%d clauses=%d built %.0fs"%(m,N,sys.argv[4],solver,B.nv,B.nc,time.time()-t0),flush=True)
    js=[None] if "nosplit" in sys.argv or "nosym" in sys.argv else range(N-m,-1,-1)
    for a in sys.argv:
        if a.startswith("j="): js=list(map(int,a[2:].split(',')))
    allu=True
    for j in js:
        t1=time.time(); sat=B.S.solve(assumptions=[] if j is None else [case(B,N,m,j)]); allu&=not sat; msg="no profile"
        if sat:
            P=B.profile(); R=L.rk(P); msg="PROFILE %s direct search, usable prefix: %s; stable order: %s"%(P,L.usable(R,N,S,S,facts),L.order(R,N,S,S))
        print("  case %s: %s %.1fs"%(j,msg,time.time()-t1),flush=True)
    print("  => %s total %.0fs"%("all cases without a profile" if allu else "a profile exists",time.time()-t0),flush=True)
