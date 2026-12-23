// Proposition 9.4(b),(c): swaps at distance one and two on the cycle, three classes of agents with class-level weak orders (rank tables r[c][d], smaller = better,
// ties allowed, own class included). An order of types is stable if no window (w,x,y,z) has r[x][z]<r[x][w] && r[y][w]<r[y][z].
// Exact decision by memoised DFS over (remaining counts, last three types), for every start triple.
// usage: class_search nmin nmax     all class sizes and all 13^3 tables for each n
package main
import ("fmt";"os";"strconv";"time")
var k int; var cyc bool
func weak(k int) [][]int { var out [][]int; r:=make([]int,k)
 var rec func(i int); rec=func(i int){ if i==k { mx:=0; for _,v:=range r{ if v>mx{mx=v}}; seen:=make([]bool,mx+1); for _,v:=range r{seen[v]=true}; for _,s:=range seen{ if !s {return}}; out=append(out,append([]int{},r...)); return}
  for v:=0;v<k;v++{ r[i]=v; rec(i+1)}}; rec(0); return out}
type T struct{ bad [6][6][6][6]bool; cnt [6]int; n int; memo map[uint64]bool; f [4]int; nodes int}
func (t*T) setup(r [][]int){ for w:=0;w<k;w++{for x:=0;x<k;x++{for y:=0;y<k;y++{for z:=0;z<k;z++{ t.bad[w][x][y][z]= r[x][z]<r[x][w] && r[y][w]<r[y][z]}}}}}
func (t*T) go_(left int,v,w,x,y int) bool { t.nodes++
 if left==0 { if !cyc {return true}; q:=[8]int{v,w,x,y,t.f[0],t.f[1],t.f[2],t.f[3]}; for i:=1;i<4;i++{ if t.bad[q[i]][q[i+1]][q[i+2]][q[i+3]] {return false}}; for i:=0;i<4;i++{ if t.bad[q[i]][q[i+1]][q[i+3]][q[i+4]] {return false}}; return true }
 key:=uint64(v*216+w*36+x*6+y); for i:=0;i<k;i++{ key=key*32+uint64(t.cnt[i])}
 if t.memo[key] {return false}
 for z:=0;z<k;z++{ if t.cnt[z]>0 && !t.bad[w][x][y][z] && !t.bad[v][w][y][z] { t.cnt[z]--; ok:=t.go_(left-1,w,x,y,z); t.cnt[z]++; if ok {return true}}}
 t.memo[key]=true; return false}
func (t*T) stable() bool { // some stable order?
 for a:=0;a<k;a++{ if t.cnt[a]==0 {continue}; t.cnt[a]--
  for b:=0;b<k;b++{ if t.cnt[b]==0 {continue}; t.cnt[b]--
   for c:=0;c<k;c++{ if t.cnt[c]==0 {continue}; t.cnt[c]--
     ok:=false; for d:=0;d<k&&!ok;d++{ if t.cnt[d]==0||t.bad[a][b][c][d] {continue}; t.cnt[d]--
      if cyc || t.memo==nil { t.memo=map[uint64]bool{} }; t.f=[4]int{a,b,c,d}; ok=t.go_(t.n-4,a,b,c,d); t.cnt[d]++}
     t.cnt[c]++; if ok { t.cnt[b]++; t.cnt[a]++; return true}}
   t.cnt[b]++}
  t.cnt[a]++}
 return false}
func main(){ cyc=true; k=3; n0,_:=strconv.Atoi(os.Args[1]); n1,_:=strconv.Atoi(os.Args[2])
 W:=weak(k)
 for n:=n0;n<=n1;n++{ t0:=time.Now(); found:=0; tried:=0; var ex string
   var sizes func(i,left int,c []int); sizes=func(i,left int,c []int){ if i==k-1 { c=append(c,left)
     idx:=make([]int,k); for { r:=make([][]int,k); for i:=range r{r[i]=W[idx[i]]}
       t:=&T{n:n}; copy(t.cnt[:],c); t.setup(r); tried++; if !t.stable(){ found++; if ex=="" {ex=fmt.Sprint(c,r)}}
       j:=0; for j<k { idx[j]++; if idx[j]<len(W){break}; idx[j]=0; j++}; if j==k {break}}
     return}
    lo:=1; if i>0 {lo=c[i-1]}; for v:=lo; v*(k-i)<=left; v++{ sizes(i+1,left-v,append(append([]int{},c...),v))}}
   sizes(0,n,nil); fmt.Printf("distance 2 cycle n=%d classes=%d instances=%d without stable order=%d first %s %.0fs\n",n,k,tried,found,ex,time.Since(t0).Seconds())
}}
