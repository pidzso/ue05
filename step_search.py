"""A search of Table 2: is there a profile on the agents 0..N (0 is s) in which no good prefix is usable?
Goal U(p,q,r;N), written p.q.r (K_m is 0.0.m): the second agent is taken from D0={1..r}+p more, the third from E0={1..r}+q more.
Every prefix 0,p1,..,pl with p1 in D0, p2 in E0, 2<=l<=L, must have a bad window, or its sets
D={d: window (w,x,y,d) good}, E={e: y prefers x to e} (w,x,y the last three agents, d,e not placed) must violate, for every shape p.q.r
listed for N-l, the condition |D&E|>=r, |D|>=r+p, |E|>=r+q, |D or E|>=r+p+q.
usage: python step_search.py N goal L known [tl=seconds]
known: N1:shape/shape/..,N2:...   or const:shape/shape (the same list for every N-l)
HOLDS: there is no such profile, so the goal holds if the listed facts do. FAILS: a profile is printed and all prefixes are tried directly.
UNDECIDED: the time limit (default 300 s) was reached. Module of step_search_cases.py and row_split.py."""
import sys,itertools,time,os,threading
import sat_model as A
pat=lambda s: tuple(map(int,s.split(".")))
def build(N,g,L,know,nosym=False):
    X=A.M(N+1); W=range(1,N+1); add=X.s.add_clause; X.nc=0; p,q,r=g; o0=p+q+r
    D0=list(range(1,r+p+1)); E0=list(range(1,r+1))+list(range(r+p+1,o0+1))
    X.D0,X.E0=D0,E0
    # names: agent 1 ranks each class of interchangeable agents increasingly
    for cl in ([a for a in range(1,r+1) if a!=1],range(r+1,r+p+1),range(r+p+1,o0+1),range(o0+1,N+1)):
        cl=[a for a in cl if a!=1]
        for a,b in ([] if nosym else zip(cl,cl[1:])): add([X.pref(1,a,b)]); X.nc+=1
    for y in range(o0+1,N+1):                # agents outside D0,E0 rank 0 last: their opinion on 0 is never asked
        for a in W:
            if a!=y: add([X.pref(y,a,0)]); X.nc+=1
    def im(k,cls):   # auxiliary literal i with clauses (.. -> i)
        new=k not in X.vid; i=X.var(k)
        if new:
            for c in cls(): add(c+[i]); X.nc+=1
        return i
    Dv=lambda w,x,v,d: im(("D",w,x,v,d),lambda:[[-X.pref(x,w,d)],[-X.pref(v,d,w)]])
    Mv=lambda w,x,v,d: im(("I",w,x,v,d),lambda:[[-X.pref(v,x,d),-Dv(w,x,v,d)]])
    Uv=lambda w,x,v,d: im(("U",w,x,v,d),lambda:[[-X.pref(v,x,d)],[-Dv(w,x,v,d)]])
    def cnt(key,I,k):
        """literal implied by 'at least k of I'; None if impossible, 0 if k<=0"""
        n=len(I)
        if k<=0: return 0
        if k>n: return None
        def s(i,j):          # implied by: at least j of I[:i]
            if j==0: return 0
            if j>i: return None
            kk=("s",key,i,j); new=kk not in X.vid; z=X.var(kk)
            if new:
                a=s(i-1,j)
                if a is not None: add([-a,z]); X.nc+=1
                b=s(i-1,j-1)
                if b is not None: add(([-b] if b else [])+[-I[i-1],z]); X.nc+=1
            return z
        return s(n,k)
    def Z(w,x,v,ex,n):
        k=("Z",w,x,v,ex); new=k not in X.vid; z=X.var(k)
        if new:
            ds=[d for d in W if d not in ex and d not in (w,x,v)]
            Md=[Mv(w,x,v,d) for d in ds]; Dd=[Dv(w,x,v,d) for d in ds]; Ed=[X.pref(v,x,d) for d in ds]; Ud=[Uv(w,x,v,d) for d in ds]
            for (p,q,r) in know[n]:
                ls=[cnt(("M",w,x,v,ex),Md,r)]
                if p: ls.append(cnt(("Dc",w,x,v,ex),Dd,r+p))
                if q: ls.append(cnt(("Ec",frozenset(ex|{w}),x,v),Ed,r+q))
                if p and q: ls.append(cnt(("Uc",w,x,v,ex),Ud,r+p+q))
                if None in ls: continue
                add([z]+[-c for c in ls]); X.nc+=1
        return z
    for l in range(2,L+1):
        if N-l not in know: continue
        for a in D0:
            for b in E0:
                if a==b: continue
                for t in itertools.permutations([c for c in W if c not in(a,b)],l-2):
                    P=(0,a,b)+t; add([X.blk(*P[k:k+4]) for k in range(len(P)-3)]+[-Z(*P[-3:],frozenset(P[1:-3]),N-l)]); X.nc+=1
    return X
def parse(s,N,L):
    if s.startswith("const:"): l=[pat(x) for x in s[6:].split("/")]; return {n:l for n in range(N-L,N-1)}
    return {int(b.split(":")[0]):[pat(x) for x in b.split(":")[1].split("/")] for b in s.split(",")}
def direct(R,N,D0,E0,L,know):
    "direct enumeration, reads the rankings only: (good prefixes tried, first usable one or None)"
    pos=A.positions(R); n=0
    for l in range(2,L+1):
        if N-l not in know: continue
        for a in D0:
            for b in E0:
                if a==b: continue
                for t in itertools.permutations([c for c in range(1,N+1) if c not in(a,b)],l-2):
                    P=(0,a,b)+t
                    if not all(A.good(pos,*P[k:k+4]) for k in range(len(P)-3)): continue
                    n+=1; w,x,v=P[-3:]; rest=[d for d in range(1,N+1) if d not in P]
                    D={d for d in rest if A.good(pos,w,x,v,d)}; E={d for d in rest if pos[v][x]<pos[v][d]}
                    if any(len(D&E)>=r and len(D)>=r+p and len(E)>=r+q and len(D|E)>=r+p+q for p,q,r in know[N-l]): return n,P
    return n,None
def report(X,N,L,know):
    R=X.rankings(); A.show(R); n,u=direct(R,N,X.D0,X.E0,L,know)
    print("   direct enumeration: good prefixes",n,"usable prefix:",u,flush=True)
if __name__=="__main__":
    a=[x for x in sys.argv[1:] if "=" not in x]; opt=dict(x.split("=") for x in sys.argv[1:] if "=" in x)
    N,g,L=int(a[0]),pat(a[1]),int(a[2]); know=parse(a[3],N,L); name=f"U({g[0]},{g[1]},{g[2]};{N}) from {a[3]}"
    t0=time.time(); X=build(N,g,L,know); tb=time.time()-t0
    def kill(): print(name,"UNDECIDED",f"{time.time()-t0:.1f}s",flush=True); os._exit(3)
    th=threading.Timer(float(opt.get("tl",300)),kill); th.daemon=True; th.start()
    r=X.solve(); th.cancel()
    print(name,"FAILS" if r else "HOLDS","clauses",X.nc,f"build {tb:.1f}s total {time.time()-t0:.1f}s",flush=True)
    if r: report(X,N,L,know)
