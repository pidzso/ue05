"""Does an output of row_split.py refute every case? The list of cases is made again and compared with the lines of the output.
usage: python row_split_coverage.py N m largest|all output [first=k: read only the first k lines (control)]"""
import sys
import row_split as R
N,m=int(sys.argv[1]),int(sys.argv[2]); cells,cs=R.cases(N-m)
if sys.argv[3]!="all": J=set(map(int,sys.argv[3].split(","))); cs=[v for v in cs if sum(k for c,k in zip(cells,v) if c[0]) in J]
L=open(sys.argv[4]).read().splitlines()
if len(sys.argv)>5: L=L[:int(sys.argv[5].split("=")[1])]
d={tuple(map(int,l.split()[1].split(","))) for l in L if l.startswith("UNSAT ")}; bad=sum(l.startswith("SAT ") for l in L); mis=[v for v in cs if v not in d]
print("cases",len(cs),"refuted",len(cs)-len(mis),"SAT lines",bad,"COMPLETE" if not mis and not bad else f"INCOMPLETE, missing {len(mis)}")
