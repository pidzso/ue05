"""For which shapes (p,q,r) does U(p,q,r;N) hold? Sets D' and E' with |D'-E'|=p, |E'-D'|=q, |D'&E'|=r; the question is whether every profile on
0..N has a stable order 0,d,e,... with d in D', e in E'. All shapes are decided, up to domination; the minimal ones that hold and the maximal ones that fail are printed.
Method: the solver proposes a profile, a direct search looks for stable orders of the kind in it, the orders found are forbidden to be stable, and so on.
A shape fails when the direct search finds no order in the proposed profile; that profile is printed for the maximal failing shapes.
usage: python direct_shapes.py N[,N,..]"""
import sys,itertools,time
import sat_model as A
def stable_with(p,N,D,E):
    """stable orders 0,d,e,... of all agents, at most one for each pair d in D, e in E"""
    n=N+1; full=(1<<n)-1; dead=set()
    def rec(o,mask):
        if mask==full: return o
        k=(o[-3:],mask)
        if k in dead: return None
        for d in range(1,n):
            if not mask>>d&1 and A.good(p,*o[-3:],d):
                r=rec(o+(d,),mask|1<<d)
                if r: return r
        dead.add(k); return None
    out=[]
    for d in D:
        for e in E:
            if d!=e:
                r=rec((0,d,e),1|1<<d|1<<e)
                if r: out.append(r)
    return out
def sets(p,q,r): return list(range(1,p+1))+list(range(p+q+1,p+q+r+1)),list(range(p+1,p+q+r+1))
def failing(N,p,q,r):
    "None if U(p,q,r;N) holds, otherwise a profile without such an order"
    D,E=sets(p,q,r); X=A.M(N+1)
    while X.solve():
        R=X.rankings(); o=stable_with(A.positions(R),N,D,E)
        if not o: return R
        for a in o: X.unstable(a)
    return None
for N in map(int,sys.argv[1].split(",")):
    yes=[];no={};t=time.time()
    dom=lambda a,b: a[2]>=b[2] and max(0,b[0]-a[0])+max(0,b[1]-a[1])<=a[2]-b[2]   # a contains b
    for s in range(2,N+1):
        for r in range(0,s+1):
            for p in range(0,s-r+1):
                q=s-r-p; h=(p,q,r)
                if p+r==0 or q+r==0 or (p==q==0 and r<2): continue
                if any(dom(h,y) for y in yes) or any(dom(z,h) for z in no): continue
                v=failing(N,p,q,r)
                if v is None: yes.append(h)
                else: no[h]=v
    mn=[a for a in yes if not any(b!=a and dom(a,b) for b in yes)]
    mx=[a for a in no if not any(b!=a and dom(b,a) for b in no)]
    print(f"N={N} minimal shapes that hold:",*mn," maximal shapes that fail:",*mx,f" {time.time()-t:.1f}s",flush=True)
    for h in mx:
        D,E=sets(*h); print(f"  U{h} at N={N} fails: D'={D} E'={E}, profile:"); A.show(no[h])
        p=A.positions(no[h]); print("   direct enumeration: stable orders of this kind:",sum(all(A.good(p,*((0,)+c)[k:k+4]) for k in range(N-2)) for c in itertools.permutations(range(1,N+1)) if c[0] in D and c[1] in E),flush=True)
