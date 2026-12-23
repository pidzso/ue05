"""Proposition 9.2(b), and controls on other graphs. Exact decision, for a seat graph G and cardinal scores >= 0 (additive utility):
is there a profile for which every assignment has a blocking pair on an edge of G?
SAT part: g(i,A,B) = "score_i(B) > score_i(A)" (A,B disjoint sets of other agents); one clause per assignment
up to Aut(G); block aux implies the two g's. A profile without stable assignment gives a satisfying assignment.
Second part (lazy): the true g's of each agent must be realisable by a non-negative score vector; if not, an
exactly checked rational Farkas certificate gives a clause valid for every profile. So UNSAT is complete.
An instance that is found is verified by direct enumeration with integer scores over all n! assignments.
usage: python tree_search.py trees n [n ...] [without=3.2.2] | cycle n | edges 0-1,1-2,...
without=3.2.2: leave out the spider with legs 3, 2, 2 (Lemma 9.3)   """
import sys,time,itertools
from fractions import Fraction
from math import lcm
import numpy as np, networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver

def realise(cons,n,i):
    """cons: list of (A,B). returns ('ok',scores) integer or ('cut',index list)"""
    if not cons: return 'ok',[0]*n
    M=np.zeros((len(cons),n))
    for r,(A,B) in enumerate(cons):
        for a in A: M[r,a]-=1
        for b in B: M[r,b]+=1
    res=linprog(np.ones(n),A_ub=-M,b_ub=-np.ones(len(cons)),bounds=[(0,None)]*n,method='highs-ds')
    if res.status==0:
        for D in (1,2,3,4,6,12,60,840,27720,720720):
            v=[int(round(x*D)) for x in res.x]
            if all(sum(v[b] for b in B)>sum(v[a] for a in A) for A,B in cons) and min(v)>=0: return 'ok',v
        raise RuntimeError('no integer scores found')
    # Farkas: y>=0, sum y=1, M^T y<=0
    res=linprog(np.zeros(len(cons)),A_ub=M.T,b_ub=np.zeros(n),A_eq=np.ones((1,len(cons))),b_eq=[1],bounds=[(0,None)]*len(cons),method='highs-ds')
    assert res.status==0,res
    y=res.x
    for D in range(1,2000):
        mx=max(y); z=[int(round(t/mx*D)) for t in y]
        if any(z) and all(sum((z[r] if a in cons[r][1] else -z[r] if a in cons[r][0] else 0) for r in range(len(cons)) if z[r])<=0 for a in range(n)):
            return 'cut',[r for r in range(len(cons)) if z[r]]
    raise RuntimeError('certificate failed')

def leafrep(G,n):
    """cheap symmetry: leaves at the same vertex carry increasing agents (sound: sub-group of Aut)"""
    groups=[]
    for v in range(n):
        L=[u for u in G[v] if G.degree(u)==1]
        if len(L)>1: groups.append(L)
    for p in itertools.permutations(range(n)):
        if all(p[L[k]]<p[L[k+1]] for L in groups for k in range(len(L)-1)): yield p

def edgesets(G):
    E=[]
    for u,v in G.edges():
        Nu=set(G[u])-{v}; Nv=set(G[v])-{u}; c=Nu&Nv
        if Nu-c and Nv-c: E.append((u,v,sorted(Nu-c),sorted(Nv-c)))
    return E

def blocks(sc,p,E):
    for u,v,Nu,Nv in E:
        i,j=p[u],p[v]
        a=sum(sc[i][p[x]] for x in Nu); b=sum(sc[i][p[x]] for x in Nv)
        if b>a and sum(sc[j][p[x]] for x in Nu)>sum(sc[j][p[x]] for x in Nv): return True
    return False

def decide(G,limit=2400):
    n=G.number_of_nodes(); t0=time.time(); E=edgesets(G)
    s=Solver(name='cadical153'); var={}; keys=[None]
    byagent=[[] for _ in range(n)]
    def g(i,A,B):
        k=(i,A,B)
        if k not in var:
            keys.append(k); var[k]=len(keys)-1; byagent[i].append(var[k])
            r=(i,B,A)
            if r in var: s.add_clause([-var[k],-var[r]])
        return var[k]
    baux={}
    cnt=0
    for p in leafrep(G,n):
        cl=[]
        for u,v,Nu,Nv in E:
            i,j=p[u],p[v]; A=tuple(sorted(p[x] for x in Nu)); B=tuple(sorted(p[x] for x in Nv))
            k=(i,j,A,B) if i<j else (j,i,B,A)
            if k not in baux:
                a=g(i,A,B); b=g(j,B,A); keys.append(None); baux[k]=len(keys)-1
                s.add_clause([-baux[k],a]); s.add_clause([-baux[k],b])
            cl.append(baux[k])
        s.add_clause(cl); cnt+=1
    # seed cuts: exchange x>y>z cycles on all size classes via lazy theory only
    rounds=0; cuts=0
    while True:
        if not s.solve():
            return 'NONE (every instance has a stable assignment)',dict(n=n,orders=cnt,rounds=rounds,cuts=cuts,t=round(time.time()-t0,1))
        rounds+=1
        m=s.get_model(); bad=False; scores=[]
        # only g's needed by true blocks
        need=[set() for _ in range(n)]
        for (i,j,A,B),b in baux.items():
            if b<=len(m) and m[b-1]>0: need[i].add((A,B)); need[j].add((B,A))
        for i in range(n):
            cons=sorted(need[i]); 
            while True:
                st,x=realise(cons,n,i)
                if st=='ok': scores.append(x); break
                bad=True; cuts+=1
                cc=[cons[r] for r in x]
                # apply the same cut under all agent relabellings if small (sound by symmetry)
                sup=sorted({a for A,B in cc for a in A+B})
                add_sym(s,var,cc,sup,i,n,g)
                drop=cc[0]; cons=[c for c in cons if c!=drop]
        if not bad:
            assert all(blocks(scores,p,E) for p in itertools.permutations(range(n)))
            return 'EXISTS (instance without stable assignment, all assignments tried)',dict(n=n,orders=cnt,rounds=rounds,cuts=cuts,t=round(time.time()-t0,1),scores=scores)
        if time.time()-t0>limit: return 'TIMEOUT',dict(n=n,orders=cnt,rounds=rounds,cuts=cuts,t=round(time.time()-t0,1))
def add_sym(s,var,cc,sup,i,n,g):
    k=len(sup)
    for ag in range(n):
        oth=[a for a in range(n) if a!=ag]
        for q in itertools.permutations(oth,k):
            mp=dict(zip(sup,q)); lits=[]
            for A,B in cc:
                key=(ag,tuple(sorted(mp[a] for a in A)),tuple(sorted(mp[b] for b in B)))
                if key not in var: lits=None; break
                lits.append(-var[key])
            if lits is not None: s.add_clause(lits)

if __name__=='__main__':
    m=sys.argv[1]
    if m=='trees':
      for n in [int(a) for a in sys.argv[2:] if a.isdigit()]:
        k=[0,0,0]
        spider=nx.Graph([(0,1),(1,2),(2,3),(0,4),(4,5),(0,6),(6,7)])
        for T in nx.nonisomorphic_trees(n):
            T=nx.convert_node_labels_to_integers(T); k[0]+=1
            it=sum(1 for u,v in T.edges() if T.degree(u)>1 and T.degree(v)>1)
            if it<=1: k[1]+=1; print(sorted(T.edges()),'covered by Proposition 9.2(a)'); continue
            if 'without=3.2.2' in sys.argv and nx.is_isomorphic(T,spider): print(sorted(T.edges()),'LEFT OUT: spider with legs 3, 2, 2'); continue
            r=decide(T); k[2]+=r[0][:4]=='NONE'; print(sorted(T.edges()),*r,flush=True)
        print(f'trees on {n} vertices: {k[0]}, covered by (a): {k[1]}, decided NONE: {k[2]}')
    elif m=='cycle': print(m,sys.argv[2],*decide(nx.cycle_graph(int(sys.argv[2]))))
    else:
        G=nx.Graph([tuple(map(int,e.split('-'))) for e in sys.argv[2].split(',')]); print(sys.argv[2],*decide(G))
