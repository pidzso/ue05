"""Theorem E(b): the path with arbitrary REAL scores, swaps of adjacent agents including the two end swaps.
Agent i has a strict ranking of the others and of the value 0 (item n). The end swap of a1 and a2 (a3 next) blocks if and only if
a1 ranks a3 above 0 and a2 ranks 0 above a3. One clause per order up to reversal; the agents 1..n-1 are numbered by the ranking of agent 0.
A profile that is found is printed as an integer score matrix, and all orders are tried directly with the utilities.
usage: python real_scores.py n [n ...]"""
import sys,time,itertools
from pysat.solvers import Solver
for n in map(int,sys.argv[1:]):
    t0=time.time(); s=Solver(name='cadical153'); P={}; c=0
    for i in range(n):
        I=[a for a in range(n+1) if a!=i]
        for j,k in itertools.combinations(I,2): c+=1; P[i,j,k]=c; P[i,k,j]=-c
        for a,b,d in itertools.permutations(I,3):
            if a<b and a<d: s.add_clause([-P[i,a,b],-P[i,b,d],-P[i,d,a]])
    for j,k in itertools.combinations(range(1,n),2): s.add_clause([P[0,j,k]])
    B={}; E={}
    for w,x,y,z in itertools.permutations(range(n),4):
        if x<y: c+=1; B[w,x,y,z]=B[z,y,x,w]=c; s.add_clause([-c,P[x,z,w]]); s.add_clause([-c,P[y,w,z]])
    for x,y,z in itertools.permutations(range(n),3): c+=1; E[x,y,z]=c; s.add_clause([-c,P[x,z,n]]); s.add_clause([-c,P[y,n,z]])
    m=0
    for p in itertools.permutations(range(n)):
        if p[0]<p[-1]: s.add_clause([B[p[k:k+4]] for k in range(n-3)]+[E[p[:3]],E[p[::-1][:3]]]); m+=1
    r=s.solve(); print('n',n,'orders',m,'SAT: instance without stable order' if r else 'UNSAT: always a stable order',f'{time.time()-t0:.1f}s',flush=True)
    if r:
        M=s.get_model(); T=lambda l:(M[abs(l)-1]>0)==(l>0); sc=[]
        for i in range(n):
            o=sorted([a for a in range(n+1) if a!=i],key=lambda j:sum(1 for k in range(n+1) if k not in(i,j) and T(P[i,j,k]))); z=o.index(n)
            v=[0]*n
            for r_,a in enumerate(o):
                if a<n: v[a]=r_-z
            sc.append(v)
        def u(a,p,W): return sum(sc[a][W[q]] for q in (p-1,p+1) if 0<=q<n)
        st=0
        for p in itertools.permutations(range(n)):
            ok=True
            for i in range(n-1):
                W=list(p); W[i],W[i+1]=W[i+1],W[i]
                if u(p[i],i+1,W)>u(p[i],i,p) and u(p[i+1],i,W)>u(p[i+1],i+1,p): ok=False; break
            st+=ok
        print('  scores',sc,'direct enumeration: stable orders:',st,flush=True)
