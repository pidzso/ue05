"""K_m(N) by a direct search over all orders 0,c,d,... with c,d in S={1..m} (agent 0 is the prescribed first agent s).
Naming: the agents of S, and those outside S, are numbered in the order in which agent N ranks them.
usage: python direct_K.py m N [N ...]
HOLDS: no profile without such an order. FAILS: a profile is printed and all orders are tried directly."""
import sys,itertools,time
import sat_model as A
m=int(sys.argv[1])
for N in map(int,sys.argv[2:]):
    t=time.time(); X=A.M(N+1); piv=N; c=0
    for C in ([v for v in range(1,m+1) if v!=piv],[v for v in range(m+1,N+1) if v!=piv]):
        for a,b in zip(C,C[1:]): X.s.add_clause([X.pref(piv,a,b)])
    for q in itertools.permutations(range(1,N+1)):
        if q[0]<=m and q[1]<=m: X.unstable((0,)+q); c+=1
    r=X.solve(); print(f"K_{m}({N}) orders {c}","FAILS" if r else "HOLDS",f"{time.time()-t:.1f}s",flush=True)
    if r:
        R=X.rankings(); A.show(R); p=A.positions(R)
        st=sum(all(A.good(p,*((0,)+q)[k:k+4]) for k in range(N-2)) for q in itertools.permutations(range(1,N+1)) if q[0]<=m and q[1]<=m)
        print("   direct enumeration: stable orders of this kind:",st,flush=True)
