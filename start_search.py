"""T(18) and T(19), the last two lines of Table 2: T(N+1) from K_t(N-l) for the listed lengths l. S is the set of all agents 1..N, 0 is s.
Only the last three agents w,x,v of a prefix enter the count of D&E, so for l>=4 at least t+l-3 agents are asked for.
"no profile" proves T(N+1); a solution of the formula proves nothing, because the condition is weakened. Uses second_model.py.
usage: python start_search.py solver N l:t,l:t,.. [test]      lengths 2 to 5
test: fixed profiles; the formula must have a solution exactly when the direct search finds no usable prefix"""
import sys,time,random,itertools as I
import second_model as L
solver,N=sys.argv[1],int(sys.argv[2]); K={int(a.split(":")[0]):int(a.split(":")[1]) for a in sys.argv[3].split(",")}; T0=time.time(); B=L.Base(N,solver); V=range(1,N+1); pr=B.pr
need={l:t+max(0,l-3) for l,t in K.items()}; assert set(K)<={2,3,4,5}
for a in range(2,N): B.add([pr(1,a,a+1)])
def count(lits,top):
    prev=[None]*(top+1)
    for i,a in enumerate(lits):
        cur=[None]*(top+1)
        for j in range(1,min(i+1,top)+1):
            cur[j]=B.new()
            if prev[j] is not None: B.add([-prev[j],cur[j]])
            if j==1: B.add([-a,cur[1]])
            elif prev[j-1] is not None: B.add([-a,-prev[j-1],cur[j]])
        prev=cur
    return prev
def lits(w,x,v,ys):
    o=[]
    for y in ys:
        z=B.new(); B.add([-B.good(w,x,v,y),-pr(v,x,y),z]); o.append(z)
    return o
if 2 in K:
    for x,v in I.permutations(V,2): B.add([-count(lits(0,x,v,[y for y in V if y not in(x,v)]),need[2])[need[2]]])
for w,x,v in I.permutations(V,3):
    ys=[y for y in V if y not in(w,x,v)]; c=count(lits(w,x,v,ys),max(need[l] for l in need if l>2))
    if 3 in K: B.add([-c[need[3]],-B.good(0,w,x,v)])
    if 4 in K:
        for p in ys: B.add([-c[need[4]],-B.good(0,p,w,x),-B.good(p,w,x,v)])
    if 5 in K:
        for o,p in I.permutations(ys,2): B.add([-c[need[5]],-B.good(0,o,p,w),-B.good(o,p,w,x),-B.good(p,w,x,v)])
print("T(%d) from %s, %s vars=%d clauses=%d built %.0fs"%(N+1,", ".join("K_%d(%d)"%(K[l],N-l) for l in sorted(K)),solver,B.nv,B.nc,time.time()-T0),flush=True)
def direct(R):
    "reads the profile only: a good prefix of a listed length that meets the (weakened) condition"
    for l in sorted(K):
        for p in I.permutations(V,l):
            q=(0,)+p; w,x,v=q[-3:]
            if not all(L.isgood(R,*q[k:k+4]) for k in range(l-2)): continue
            if sum(1 for y in V if y not in(w,x,v) and L.isgood(R,w,x,v,y) and R[v][x]<R[v][y])>=need[l]: return p
if "test" in sys.argv:
    rng=random.Random(9); tab={}; P=L.rnd(N,rng); P[1]=[0]+list(range(2,N+1))
    # start from solutions of the formula and change them by swaps, so that both outcomes occur; agent 1 keeps its ranking of the others
    for it in range(150):
        if it%5==0:
            B.S.solve(assumptions=[z if rng.random()<.5 else -z for z in rng.sample([B.P[k] for k in B.P if k[0]>1],3)])
            try: P=B.profile()
            except TypeError: continue
        else:
            i=rng.randint(2,N); a=rng.randrange(N-1); P[i][a],P[i][a+1]=P[i][a+1],P[i][a]
        R=L.rk(P); k=(B.S.solve(assumptions=[z if R[i][a]<R[i][b] else -z for (i,a,b),z in B.P.items()]),direct(R) is None); tab[k]=tab.get(k,0)+1
    print("   test (formula has a solution, direct search finds none)",tab,"AGREE" if len(tab)==2 and all(a==b for a,b in tab) else "DISAGREE"); sys.exit()
r=B.S.solve()
print("  ","PROFILE %s; direct search, usable prefix: %s"%(B.profile(),direct(L.rk(B.profile()))) if r else "no profile: any agent can start on %d agents"%(N+1),"%.1fs"%(time.time()-T0),flush=True)
