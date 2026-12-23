# One search of Table 2 for a goal K_m(N): every good prefix of length l with p1,p2 in S leaves at most t_l - 1 unplaced agents in D&E.
# The cases are the rows of three members of S (the matrix of Section 11), or only the largest row sum. Shares no code with step_search.py and row_split.py.
# usage: python row_split_second.py N m l:t,l:t,.. [solver=cadical195] [enc=cnt|sub] [inc] [first=c: cases whose first row sum is c] [only=i-j] [largest=j,j,..: split by the largest row sum only]
#   enc: the bounds on D&E by counters (cnt) or by listing subsets (sub); inc: one incremental solver for all cases. Module of start_search_second.py.
# Agents 0 = s, S = 1..m, outsiders m+1..N. "x: p>q": x ranks p above q. Window (w,x,y,z) is bad iff x: z>w and y: w>z.
import itertools as I, sys, time, collections
from pysat.solvers import Solver

def cases(n):
    """all 3 x n 0/1 matrices up to permuting rows and columns, as cell vectors: v[c] columns of type c, bit 2,1,0 of c = row 1,2,3.
    Representative of an orbit: row sums non-increasing, then the largest vector. Also returns the total orbit size (must be C(n+7,7))."""
    def vec(k,r):
        if k==1: yield (r,); return
        for a in range(r+1):
            for t in vec(k-1,r-a): yield (a,)+t
    def act(v,p):
        u=[0]*8
        for c in range(8):
            b=((c>>2)&1,(c>>1)&1,c&1); u[4*b[p[0]]+2*b[p[1]]+b[p[2]]]+=v[c]
        return tuple(u)
    sums=lambda v:tuple(sum(v[c] for c in range(8) if c>>(2-r)&1) for r in range(3))
    orb=collections.defaultdict(set)
    for v in vec(8,n):
        im=[act(v,p) for p in I.permutations(range(3))]
        rep=max((sums(u),u) for u in im); assert rep[0][0]>=rep[0][1]>=rep[0][2]
        orb[rep].add(v)
    L=sorted(orb,reverse=True)
    return [(s,v) for s,v in L],sum(map(len,orb.values()))

class F:
    "the formula without any symmetry clause; clauses kept as a list"
    def __init__(s,N,m,th,enc):
        s.N,s.m,s.th,s.nv,s.C,s.P,s.G=N,m,th,0,[],{},{}
        V=range(1,N+1); S=range(1,m+1); Y=range(m+1,N+1)
        for i in V:                                     # ranking of agent i: a total order, both cyclic triangles excluded
            o=[a for a in range(N+1) if a!=i and (a or i<=m)]     # outsiders never compare s
            for a,b in I.combinations(o,2): s.nv+=1; s.P[i,a,b]=s.nv; s.P[i,b,a]=-s.nv
            for a,b,c in I.combinations(o,3):
                s.C+=[[-s.P[i,a,b],-s.P[i,b,c],-s.P[i,c,a]],[-s.P[i,b,a],-s.P[i,c,b],-s.P[i,a,c]]]
        P=s.P
        def z(w,x,v,d):                                 # true if d in D&E: v: x>d, and not bad (x: d>w and v: w>d)
            t=s.new(); s.C+=[[-P[v,x,d],-P[x,w,d],t],[-P[v,x,d],-P[v,d,w],t]]; return t
        for l,t in sorted(th.items()):
            for tail in I.permutations(V,min(l,3)):     # the last three agents (s,p1,p2) for l=2
                if l==2:
                    if tail[0]>m or tail[1]>m: continue
                    s.few([],[z(0,*tail,d) for d in V if d not in tail],t,enc)
                elif l==3:
                    if tail[0]>m or tail[1]>m: continue
                    s.few([-s.good(0,*tail)],s.zs(z,tail),t,enc)
                elif l==4:
                    if tail[0]>m: continue
                    zz=s.zs(z,tail)
                    for p in S:
                        if p in tail: continue
                        q=[u for u,d in zip(zz,[d for d in V if d not in tail]) if d!=p]
                        s.few([-s.good(0,p,*tail[:2]),-s.good(p,*tail)],q,t,enc)
        s.cnt={b:s.counter([P[b,y,0] for y in Y]) for b in S}   # cnt[b][k]: true if at least k outsiders above s
    def new(s): s.nv+=1; return s.nv
    def zs(s,z,tail):
        if ('z',tail) not in s.G: s.G['z',tail]=[z(*tail,d) for d in range(1,s.N+1) if d not in tail]
        return s.G['z',tail]
    def good(s,w,x,y,z):
        if (w,x,y,z) not in s.G:
            g=s.G[w,x,y,z]=s.new(); s.C+=[[-s.P[x,w,z],g],[-s.P[y,z,w],g]]
        return s.G[w,x,y,z]
    def few(s,cond,lits,t,enc):
        if enc=="sub":
            for A in I.combinations(lits,t): s.C.append(cond+[-a for a in A])
        else: s.C.append(cond+[-s.counter(lits,t)[t]])
    def counter(s,lits,top=None):
        top=top or len(lits); prev=[]
        for a in lits:                                  # prev[j-1] true if at least j of the literals seen are true
            cur=[s.new() for _ in range(min(len(prev)+1,top))]
            s.C.append([-a,cur[0]])
            for j in range(len(prev)): s.C.append([-prev[j],cur[j]])
            for j in range(1,len(cur)): s.C.append([-a,-prev[j-1],cur[j]])
            prev=cur
        return [None]+prev
    def assume(s,case):
        "units of one case; cells are filled with outsiders m+1, m+2, ... in the order of the cell number"
        (c1,c2,c3),v=case; P,m,N=s.P,s.m,s.N; A=[]; y=m+1
        for c in range(8):
            for i in range(v[c]):
                for r in (1,2,3): A.append(P[r,y,0] if c>>(3-r)&1 else P[r,0,y])
                if i: A.append(P[1,y-1,y])               # inside a cell: numbered by the ranking of agent 1
                y+=1
        assert y==N+1
        for b in range(4,m+1):
            if c3<N-m: A.append(-s.cnt[b][c3+1])
            if b>4: A.append(P[m+1,b-1,b])
        return A
    def profile(s,model):
        M=set(model); R={}
        for i in range(1,s.N+1):
            o=[a for a in range(s.N+1) if a!=i and (a or i<=s.m)]
            R[i]=sorted(o,key=lambda a:-sum(s.P[i,a,b] in M for b in o if b!=a))
            if i>s.m: R[i].append(0)
        return R

def best(R,N,m,maxl=4):
    "direct check, reads the profile only: for every length the largest number of unplaced agents in D&E over good prefixes"
    r={i:{a:k for k,a in enumerate(L)} for i,L in R.items()}; out={}
    ok=lambda w,x,y,z: not(r[x][z]<r[x][w] and r[y][w]<r[y][z])
    for l in range(2,maxl+1):
        for p in I.permutations(range(1,N+1),l):
            if p[0]>m or p[1]>m: continue
            q=(0,)+p
            if all(ok(*q[i:i+4]) for i in range(l-2)):
                w,x,v=q[-3:]; out[l]=max(out.get(l,0),sum(1 for d in range(1,N+1) if d not in p and ok(w,x,v,d) and r[v][x]<r[v][d]))
    return out

def largest(f,N,m,j):
    "units of the case: agent 1 has the largest row sum, j; the other members, the outsiders above s and those below s are each numbered by agent 1's ranking"
    P=f.P; A=[P[1,b,b+1] for b in range(2,m)]+[P[1,y,0] if y<=m+j else P[1,0,y] for y in range(m+1,N+1)]+[P[1,y,y+1] for y in range(m+1,N)]
    if j<N-m: A+=[-f.cnt[b][j+1] for b in range(2,m+1)]
    return A

def main():
    a=sys.argv; N,m=int(a[1]),int(a[2]); th={int(x.split(':')[0]):int(x.split(':')[1]) for x in a[3].split(',')}
    opt=dict(x.split('=',1) for x in a[4:] if '=' in x); solver,enc=opt.get("solver","cadical195"),opt.get("enc","cnt")
    T0=time.time(); f=F(N,m,th,enc)
    if "largest" in opt: todo=[("largest row sum %d"%j,largest(f,N,m,j)) for j in map(int,opt["largest"].split(','))]
    else:
        L,tot=cases(N-m); from math import comb; assert tot==comb(N-m+7,7)     # the orbits contain every matrix type exactly once
        ix=[i for i in range(len(L)) if "first" not in opt or L[i][0][0]==int(opt["first"])]; print("cases of this kind: %d of %d"%(len(ix),len(L)))
        if "only" in opt: lo,hi=map(int,opt["only"].split('-')); ix=[i for i in ix if lo<=i<=hi]
        todo=[("%d rows %s cells %s"%(i,"".join(map(str,L[i][0])),"".join(map(str,L[i][1]))),f.assume(L[i])) for i in ix]
    print("K_%d(%d), at most t-1 agents for l:t = %s, %s, %s: %d vars %d clauses %.1fs; %d cases to do"%(m,N,a[3],solver,enc,f.nv,len(f.C),time.time()-T0,len(todo)),flush=True)
    inc=Solver(name=solver,bootstrap_with=f.C) if "inc" in a else None; un=0
    for name,A in todo:
        t=time.time(); sv=inc
        if inc: sat=inc.solve(assumptions=A)
        else: sv=Solver(name=solver,bootstrap_with=f.C+[[x] for x in A]); sat=sv.solve()
        msg="UNSAT"; un+=not sat
        if sat:
            R=f.profile(sv.get_model()); b=best(R,N,m,max(th)); msg="SAT, profile %s, direct check %s: largest number of agents in D&E by length %s"%(R,"OK" if all(b.get(l,0)<t_ for l,t_ in th.items()) else "WRONG",b)
        print("case %s %s %.1fs"%(name,msg,time.time()-t),flush=True)
        if not inc: sv.delete()
    print("END %d of %d cases UNSAT, total %.0fs"%(un,len(todo),time.time()-T0))
if __name__=="__main__": main()
