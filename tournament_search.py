"""Proposition 10.3: is there a profile of arbitrary TOURNAMENT preferences (no transitivity) in which no stable order starts with agent 0?
usage: python tournament_search.py n [n ...]          all orders that start with 0
       python tournament_search.py first2=1,2 n ..    only the orders 0,c,d,.. with {c,d}={1,2} (control: a profile exists)
A profile that is found is printed (for each agent x and each a the agents b with a preferred to b), and all orders are tried directly."""
import sys, itertools, time
from pysat.solvers import Solver
F=set(map(int,sys.argv[1].split("=")[1].split(","))) if sys.argv[1].startswith("first2=") else None
for n in map(int,sys.argv[2 if F else 1:]):
    vid={}; s=Solver(name="cadical153"); t=time.time(); cnt=0
    def pref(x,a,b):
        return vid.setdefault((x,a,b),len(vid)+1) if a<b else -vid.setdefault((x,b,a),len(vid)+1)
    def blk(w,x,y,z):
        k=("b",w,x,y,z)
        if k not in vid:
            v=vid[k]=len(vid)+1; s.add_clause([-v,pref(x,z,w)]); s.add_clause([-v,pref(y,w,z)])
        return vid[k]
    orders=[(0,)+p for p in itertools.permutations(range(1,n)) if not F or set(p[:2])==F]
    for p in orders: s.add_clause([blk(*p[i:i+4]) for i in range(n-3)]); cnt+=1
    r=s.solve()
    print(f"tournaments n={n} orders={cnt}","SAT: profile without such an order" if r else "UNSAT: every profile has a stable order",f"{time.time()-t:.1f}s",flush=True)
    if r:
        L=set(s.get_model()); val=lambda l:(l in L) if l>0 else (-l not in L); Q={(x,a,b):val(pref(x,a,b)) for x in range(1,n) for a in range(n) for b in range(n) if len({x,a,b})==3}
        assert all(Q[x,a,b]!=Q[x,b,a] for x,a,b in Q)
        for x in range(1,n): print("  ",x,{a:[b for b in range(n) if b not in(x,a) and Q[x,a,b]] for a in range(n) if a!=x})
        print("  direct enumeration: stable orders of this kind:",sum(not any(Q[p[i+1],p[i+3],p[i]] and Q[p[i+2],p[i],p[i+3]] for i in range(n-3)) for p in orders),flush=True)
