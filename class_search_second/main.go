// Proposition 9.4(b),(c). Shares no code with class_search. Three classes of agents, class-level strict rankings (agents of one class are tied). Does a cyclic order with no blocking pair at distance <=D exist?
// usage: class_search_second D nmin nmax
package main
import ("fmt";"os";"strconv")
var D int
var v [3][3]int
var need [3]int
var seq []int
var n int
var seen map[uint64]bool
func bad(w,x,y,z int) bool { return v[x][z]>v[x][w] && v[y][w]>v[y][z] }
// windows ending at position i (linear)
func okEnd(i int) bool {
  if i>=3 && bad(seq[i-3],seq[i-2],seq[i-1],seq[i]) {return false}
  if D==2 && i>=4 && bad(seq[i-4],seq[i-3],seq[i-1],seq[i]) {return false}
  return true }
func closeOK() bool {
  g:=func(i int) int {return seq[i%n]}
  for i:=n-4;i<n;i++ { if i>=0 {
    if i+3>=n && bad(g(i),g(i+1),g(i+2),g(i+3)) {return false}
    if D==2 && i+4>=n && bad(g(i),g(i+1),g(i+3),g(i+4)) {return false} } }
  return true }
func rec() bool {
  if len(seq)==n { return closeOK() }
  var k uint64
  if len(seq)>=4 { L:=len(seq)
    for c:=0;c<3;c++ {k=k<<5|uint64(need[c])}
    for j:=0;j<4;j++ {k=k<<2|uint64(seq[j]);k=k<<2|uint64(seq[L-1-j])}
    if seen[k] {return false} }
  for c:=0;c<3;c++ { if need[c]>0 { need[c]--; seq=append(seq,c)
    if okEnd(len(seq)-1) && rec() {return true}
    seq=seq[:len(seq)-1]; need[c]++ } }
  if len(seq)>=4 {seen[k]=true}
  return false }
func exists(s [3]int, r [3][3]int) bool { v=r;n=s[0]+s[1]+s[2]
  for c:=0;c<3;c++ { if s[c]==0 {continue}; need=s;need[c]--;seq=[]int{c};seen=map[uint64]bool{}; if rec() {return true}; if s[c]>0 {break} }
  return false }
func main(){
  D,_=strconv.Atoi(os.Args[1]); a,_:=strconv.Atoi(os.Args[2]); b,_:=strconv.Atoi(os.Args[3])
  P:=[][3]int{{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}
  for m:=a;m<=b;m++ { cnt,tot:=0,0; first:=""
    for x:=1;x<=m;x++ {for y:=x;x+2*y<=m;y++ { z:=m-x-y
      for _,p:=range P {for _,q:=range P {for _,r:=range P { tot++
        if !exists([3]int{x,y,z},[3][3]int{p,q,r}) {cnt++; if first=="" {first=fmt.Sprint([3]int{x,y,z},p,q,r)}} }}} }}
    fmt.Printf("cycle D=%d n=%d class profiles %d without stable order %d first %s\n",D,m,tot,cnt,first) }
}
