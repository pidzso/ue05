# python gen/mutate.py <outdir>: writes mutated copies of the three files; every copy must fail to compile.
# Cyc9, H12a: the first swap of two neighbours in one ranking that creates a stable cyclic order / a prefix with 5 agents,
# made both in the list and in the number. H12b: the swap in the list only. Step95, StepK: a weaker hypothesis.
# H95: H(N) claimed from N = 95 on. C23: P(n) claimed for n <= 23 from T(n), n <= 19.
import sys,os,itertools as I
here=os.path.dirname(os.path.abspath(__file__)); root=os.path.dirname(here); out=sys.argv[1]
src=open(os.path.join(here,"gen_profiles.py"),encoding="utf-8").read()
exec(src[src.index("CYC="):src.index("log=[]")])
rd=lambda f:open(os.path.join(root,f),encoding="utf-8").read()
def wr(f,s): open(os.path.join(out,f),"w",encoding="utf-8",newline="\n").write(s)
def rep(s,a,b): assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
def num(L):
    n=len(L); r=ranks(L); return sum(r[x][y]<<(4*(n*x+y)) for x in range(n) for y in range(n))
def swaps(L):
    for x in range(len(L)):
        for k in range(len(L)-2):
            M=[list(R) for R in L]; M[x][k],M[x][k+1]=M[x][k+1],M[x][k]; yield x,k,M
def stable(L):
    n=len(L); r=ranks(L)
    for q in I.permutations(range(1,n)):
        c=(0,)+q; c+=c[:3]
        if not any(bad(r,*c[k:k+4]) for k in range(n)): return c[:n]
def pref(L):
    r=ranks(L)
    for l in (2,3,4):
        for p in I.permutations(range(1,13),l):
            q=(0,)+p
            if p[0]>5 or p[1]>5 or any(bad(r,*q[k:k+4]) for k in range(l-2)): continue
            w,x,v=q[-3:]
            if sum(1 for d in range(1,13) if d not in p and not bad(r,w,x,v,d) and r[v][x]<r[v][d])>=5: return q
# the text of one ranking inside the table, with its place made unique by the whole table
tab=lambda L:",\n    ".join("["+", ".join(map(str,R))+"]" for R in L)
L=CYC[9]
for x,k,M in swaps(L):
    w=stable(M)
    if w: break
print(f"Cyc9: agent {x}, places {k},{k+1} swapped; stable cyclic order {w}")
wr("mut-Cyc9.lean",rep(rep(rd("Cycles.lean"),tab(L),tab(M)),hex(num(L)),hex(num(M))))
P12[0]=list(range(1,13)); L=[P12[i] for i in range(13)]
for x,k,M in swaps(L):
    w=pref(M)
    if w: break
print(f"H12a, H12b: agent {x}, places {k},{k+1} swapped; good prefix with five agents {w}")
h=rep(rd("H12.lean"),tab(L),tab(M)); wr("mut-H12b.lean",h); wr("mut-H12a.lean",rep(h,hex(num(L)),hex(num(M))))
s=rd("Steps.lean")
wr("mut-Step95.lean",rep(s,"theorem K5_step {N : ℕ} (hN : 96 ≤ N)","theorem K5_step {N : ℕ} (hN : 95 ≤ N)"))
wr("mut-StepK.lean",rep(s,"(h : K t (N - 2)) (h1 : 2 * t + 2 ≤ m)","(h : K t (N - 2)) (h1 : 2 * t + 1 ≤ m)"))
wr("mut-H95.lean",rep(s,"theorem H_of_ge_96 {N : ℕ} (hN : 96 ≤ N)","theorem H_of_ge_96 {N : ℕ} (hN : 95 ≤ N)"))
wr("mut-C23.lean",rep(s,"(hT : ∀ n, n ≤ 19 → T n) : ∀ n, n ≤ 22 → Ex n","(hT : ∀ n, n ≤ 19 → T n) : ∀ n, n ≤ 23 → Ex n"))
