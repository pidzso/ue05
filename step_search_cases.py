"""The formula of step_search.py for a goal K_m(N), split into cases; two worker processes, a fresh solver for each case.
Case j: agent 1 is a member of S={1..m} with the largest number of outsiders (agents m+1..N) ranked above 0, and this number is j;
agent 1 ranks the outsiders increasingly, so outsiders m+1..m+j are above 0 for it and the rest below, and every other member of S has at most j outsiders above 0.
The cases 0..N-m cover everything.
usage: python step_search_cases.py N m L known [cases=a,b,..]     (known as in step_search.py)"""
import sys,time,subprocess
from pysat.card import CardEnc,EncType
import step_search as C
def one(N,m,L,know,j):
    t0=time.time(); X=C.build(N,(0,0,m),L,C.parse(know,N,L)); add=X.s.add_clause; out=list(range(m+1,N+1))
    for k,y in enumerate(out): add([X.pref(1,y,0) if k<j else X.pref(1,0,y)])
    for b in range(2,m+1):
        if j>=len(out): break
        top=max(X.vid.values()); cnf=CardEnc.atmost([X.pref(b,y,0) for y in out],j,top_id=top,encoding=EncType.seqcounter)
        for v in range(top+1,cnf.nv+1): X.vid[("aux",v)]=v
        for c in cnf.clauses: add(c)
    r=X.solve(); print("case",j,"PROFILE" if r else "no profile",f"{time.time()-t0:.1f}s",flush=True)
    if r: C.report(X,N,L,C.parse(know,N,L))
if __name__=="__main__":
    a=[x for x in sys.argv[1:] if "=" not in x]; opt=dict(x.split("=") for x in sys.argv[1:] if "=" in x)
    N,m,L,know=int(a[0]),int(a[1]),int(a[2]),a[3]
    if "one" in opt: one(N,m,L,know,int(opt["one"])); sys.exit()
    al=list(range(N-m,-1,-1)); cs=list(map(int,opt["cases"].split(","))) if "cases" in opt else al; done=[]
    print(f"K_{m}({N}) from {know}, cases {cs}",flush=True); run=[]; t0=time.time(); todo=cs[:]
    while todo or run:
        while todo and len(run)<2:
            c=todo.pop(0); run.append((c,subprocess.Popen([sys.executable,sys.argv[0],*a[:4],f"one={c}"],stdout=subprocess.PIPE,text=True)))
        time.sleep(0.3)
        for r in run[:]:
            c,p=r
            if p.poll() is not None:
                o=p.stdout.read().rstrip(); print(o or f"case {c} CRASH",flush=True); run.remove(r)
                if f"case {c} no profile" in o: done.append(c)
    print(f"cases without a profile {len(done)} of {len(cs)};","all cases 0 to %d covered"%(N-m) if sorted(done)==sorted(al) else "NOT all cases 0 to %d"%(N-m),f"wall {time.time()-t0:.0f}s")
