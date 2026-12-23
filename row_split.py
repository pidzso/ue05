"""The formula of step_search.py for a goal K_m(N), split into cases on the rows of three members of S
(the row of a member b says which outsiders, agents m+1..N, it ranks above 0).
Members 1,2,3 have the three largest row sums, c1>=c2>=c3>=c4,c5,..; outsiders are interchangeable, so a case is the vector n[111..000] of cell sizes
(first index = member 1); inside a cell outsiders are numbered in the order of agent 1's ranking; members 4..m in the order of agent m+1's ranking.
One incremental solver, all of this as assumptions (no naming clauses in the formula). A case is refuted if and only if the solver says UNSAT under its assumptions.
usage: python row_split.py N m L known [largest=a,b: only cases whose largest row sum is in the list] [shuffle]
The run stops at the first case with a profile, which is printed and checked directly. Module of row_split_coverage.py."""
import sys,time,itertools,random
import step_search as C
def cases(y):
    """cell vectors up to permutation of the three rows, with row sums non-increasing"""
    cells=list(itertools.product((1,0),repeat=3)); out=[]
    def rec(i,left,v):
        if i==7: yield tuple(v+[left]); return
        for k in range(left,-1,-1): yield from rec(i+1,left-k,v+[k])
    for v in rec(0,y,[]):
        d=dict(zip(cells,v)); s=[sum(k for c,k in d.items() if c[r]) for r in range(3)]
        if not s[0]>=s[1]>=s[2]: continue
        im=[tuple(d[tuple(c[p.index(r)] for r in range(3))] for c in cells) for p in itertools.permutations(range(3)) if all(s[p[r]]==s[r] for r in range(3))]
        if v==max(im): out.append(v)
    return cells,out
if __name__=="__main__":
    a=[x for x in sys.argv[1:] if "=" not in x]; opt=dict(x.split("=") for x in sys.argv[1:] if "=" in x)
    N,m,L=map(int,a[:3]); know=C.parse(a[3],N,L); y=N-m; cells,cs=cases(y)
    if "largest" in opt: cs=[v for v in cs if sum(k for c,k in zip(cells,v) if c[0]) in set(map(int,opt["largest"].split(",")))]
    print(f"K_{m}({N}) from {a[3]}, cases {len(cs)}",flush=True)
    if "shuffle" in a: random.seed(5); random.shuffle(cs)
    t0=time.time(); X=C.build(N,(0,0,m),L,know,nosym=True); add=X.s.add_clause; Y=list(range(m+1,N+1))
    cnt={}                     # cnt[b,j] implied by 'at least j outsiders in row b'
    for b in range(4,m+1):
        prev={0:None}
        for i,o in enumerate(Y,1):
            cur={0:None}
            for j in range(1,i+1):
                z=X.var(("rc",b,i,j)); cur[j]=z
                if j<i: add([-prev[j],z])
                add(([-prev[j-1]] if j>1 else [])+[-X.pref(b,o,0),z])
            prev=cur
        for j in range(1,y+1): cnt[b,j]=prev[j]
    k=0; mx=0
    for v in cs:
        As=[]; o=m+1; s=[0]*3
        for c,n in zip(cells,v):
            z=list(range(o,o+n)); o+=n
            for w in z:
                for r in range(3): As.append(X.pref(r+1,w,0) if c[r] else X.pref(r+1,0,w)); s[r]+=c[r]
            As+=[X.pref(1,p,q) for p,q in zip(z,z[1:])]
        for b in range(4,m+1):
            if s[2]<y: As.append(-cnt[b,s[2]+1])
        As+=[X.pref(m+1,b,b+1) for b in range(4,m)]
        t=time.time(); r=X.s.solve(assumptions=As); dt=time.time()-t; mx=max(mx,dt); k+=1
        print(("SAT " if r else "UNSAT ")+",".join(map(str,v))+f" {dt:.2f}s",flush=True)
        if r:
            X.m=set(X.s.get_model()); print("a profile exists:"); C.report(X,N,L,know); sys.exit(1)
    print(f"END all {k} cases refuted, largest {mx:.1f}s, total {time.time()-t0:.0f}s")
