# U(p,q,r;N) by a direct search over all orders 0,d,e,... with d in D', e in E'; K_m(N) is the shape 0.0.m.
# Naming: agent 1 is in D'&E' and ranks each class of interchangeable agents increasingly.
# usage: python direct_shapes_second.py solver p.q.r N [p.q.r N ...]
from importlib import import_module; import sys,time,itertools as I
L=import_module("second_model"); solver=sys.argv[1]
for pat,N in zip(sys.argv[2::2],sys.argv[3::2]):
    p,q,r=map(int,pat.split('.')); N=int(N); D,E=L.shape(p,q,r); t0=time.time(); B=L.Base(N,solver)
    groups=[range(2,r+1),range(r+1,r+p+1),range(r+p+1,r+p+q+1),range(r+p+q+1,N+1)]
    for g in groups:
        for a in list(g)[:-1]: B.add([B.pr(1,a,a+1)])     # names of interchangeable agents (agent 1 is in D&E)
    no=0
    for d in D:
        for e in E-{d}:
            rest=[a for a in range(1,N+1) if a not in(d,e)]
            for t in I.permutations(rest):
                o=(0,d,e)+t; no+=1; B.add([-B.good(*o[k:k+4]) for k in range(N-2)])
    sat=B.S.solve(); msg="PROFILE EXISTS, U fails: %s" if sat else "no profile: U holds"
    if sat:
        P=B.profile(); msg=msg%P+" direct search for an order: %s"%L.order(L.rk(P),N,D,E)
    print("U(%s;%d) %s orders=%d clauses=%d: %s %.1fs"%(pat,N,solver,no,B.nc,msg,time.time()-t0),flush=True)
