"""The remark after Proposition 6.10: for n = 9, 12, 15 there are profiles in which no closing prefix has length 4.
A closing prefix of length m: a sequence (a_1,..,a_m), m<=n-1, with all inner windows good, (a_(m-2),a_(m-1),a_m,y) good for every agent y outside it,
and a_m prefers a_(m-1) to every agent outside it.
usage: python closing_prefix_profiles.py search n m [n m ...]   search for a profile on the agents 0..n-1 without closing prefix of length m. If 3 divides n, only profiles
                                                           are searched in which the favourite of d is the next agent of the block {3k,3k+1,3k+2} (cyclically) and
                                                           every agent is last in the ranking of its own favourite (so UNSAT speaks of these profiles only)
       python closing_prefix_profiles.py check file [reverse]     read the profiles of a data file (lines "n i : ranking of agent i, best first") and list all
                                                           sequences of length 4 directly; reverse: the ranking of agent 0 is read backwards (control)"""
import sys, time, itertools as I
from pysat.solvers import Solver
class F:
    def __init__(s,n):
        s.n=n; s.v={}; s.k=0; s.cl=[]; s.bv={}
        for x in range(n):
            o=[a for a in range(n) if a!=x]
            for a,b in I.combinations(o,2): s.k+=1; s.v[x,a,b]=s.k; s.v[x,b,a]=-s.k
            for a,b,c in I.combinations(o,3):
                s.cl.append([-s.v[x,a,b],-s.v[x,b,c],-s.v[x,c,a]]); s.cl.append([s.v[x,a,b],s.v[x,b,c],s.v[x,c,a]])
    def bl(s,w,x,y,z):   # variable implying "bad window"
        key=(w,x,y,z) if (x<y) else (z,y,x,w)
        if key not in s.bv:
            s.k+=1; s.bv[key]=s.k; w,x,y,z=key
            s.cl.append([-s.k,s.v[x,z,w]]); s.cl.append([-s.k,s.v[y,w,z]])
        return s.bv[key]
    def noclose(s,P):    # clause: P is not a closing prefix
        O=[y for y in range(s.n) if y not in P]; m=len(P)
        c=[s.bl(*P[i:i+4]) for i in range(m-3)]
        if m>=3: c+=[s.bl(P[-3],P[-2],P[-1],y) for y in O]
        c+=[s.v[P[-1],y,P[-2]] for y in O]
        s.cl.append(c)
    def solve(s):
        with Solver(name='cadical153',bootstrap_with=s.cl) as S:
            if not S.solve(): return None
            M=set(l for l in S.get_model() if l>0)
        R={}
        for x in range(s.n):
            o=[a for a in range(s.n) if a!=x]
            t=lambda a,b:(s.v[x,a,b] in M) if s.v[x,a,b]>0 else (-s.v[x,a,b] not in M)
            R[x]=sorted(o,key=lambda a:sum(t(b,a) for b in o if b!=a))
        return R
def closing(R,n,m):      # direct enumeration of all closing prefixes of length m, straight from the definition
    K={x:{a:i for i,a in enumerate(l)} for x,l in R.items()}; out=[]
    bad=lambda w,x,y,z: K[x][z]<K[x][w] and K[y][w]<K[y][z]
    for P in I.permutations(range(n),m):
        O=[y for y in range(n) if y not in P]
        if any(K[P[-1]][y]<K[P[-1]][P[-2]] for y in O): continue
        if any(bad(*P[i:i+4]) for i in range(m-3)): continue
        if m>=3 and any(bad(P[-3],P[-2],P[-1],y) for y in O): continue
        out.append(P)
    return out
if sys.argv[1]=='search':
    a=list(map(int,sys.argv[2:]))
    for n,m in zip(a[::2],a[1::2]):
        t=time.time(); f=F(n)
        if n%3==0:
            for d in range(n):
                g=3*(d//3)+(d+1)%3
                for y in range(n):
                    if y not in(d,g): f.cl+=[[f.v[d,g,y]],[f.v[g,y,d]]]
        else:
            for y in range(1,n-1): f.cl.append([f.v[0,y,y+1]])     # names: by the ranking of agent 0
        for q in I.permutations(range(n),m): f.noclose(q)
        R=f.solve(); print('n',n,'m',m,'UNSAT: no such profile' if R is None else 'SAT: profile without closing prefix of length %d'%m,'%.1fs'%(time.time()-t),flush=True)
        if R:
            for x in range(n): print(n,x,':',*R[x])
            print('   direct enumeration: closing prefixes of length',m,':',len(closing(R,n,m)),flush=True)
else:
    D={}
    for l in open(sys.argv[2]):
        if l.strip() and l[0]!='#': h,r=l.split(':'); n,x=map(int,h.split()); D.setdefault(n,{})[x]=list(map(int,r.split()))
    for n,R in D.items():
        assert sorted(R)==list(range(n)) and all(sorted(R[x]+[x])==list(range(n)) for x in R)
        if 'reverse' in sys.argv: R[0].reverse()
        c=closing(R,n,4); print('n',n,'sequences of length 4:',n*(n-1)*(n-2)*(n-3),'closing prefixes among them:',len(c),*c[:1],flush=True)
