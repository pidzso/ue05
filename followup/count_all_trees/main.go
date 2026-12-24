// Table 3, second program: all trees with n seats, those that Theorem 3.1 does not cover, and those
// of them without a greedy structure as in Theorem 4.7 whose branches satisfy the hypothesis of
// Theorem 3.1.
//
// Every tree is built once from its centroid and a multiset of rooted trees (from its two centroids
// and two rooted trees with n/2 vertices, if there are two). The number of trees is compared with
// Otter's formula. A tree in which at most one seat has four neighbours that are not leaves and all
// others have at most three is covered by Theorem 3.1; for every other tree the hypothesis is
// tested on J(T). For the structure all roots, all sets D(v) and all critical edges are tried. The
// order in condition (3) is a scheduling problem with deadlines: from the end to the beginning, place
// among the possible last chains one with the latest deadline.
//
// usage: count_all_trees nmin nmax [path]
// path: control, the only known trees (and branches) are those whose inner tree is a path.
// Trees are printed as nested brackets, rooted at the centroid; a point is a leaf of T.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
)

// a rooted tree: its size, the numbers of its vertices with exactly four and with at least five
// neighbours that are not leaves (the root has a parent), and the ids of the subtrees at the children
type rt struct {
	size, c4, c5 int
	ch           []int
}

var R []rt
var first [40]int // first id of size s

func genRooted(maxs int) {
	R = append(R, rt{size: 1})
	first[1] = 0
	first[2] = 1
	for s := 2; s <= maxs; s++ {
		var cur []int
		var rec func(rem, maxid int)
		rec = func(rem, maxid int) {
			if rem == 0 {
				t := rt{size: s, ch: append([]int(nil), cur...)}
				nl := 0
				for _, c := range cur {
					t.c4 += R[c].c4
					t.c5 += R[c].c5
					if R[c].size > 1 {
						nl++
					}
				}
				if nl+1 == 4 {
					t.c4++
				} else if nl+1 >= 5 {
					t.c5++
				}
				R = append(R, t)
				return
			}
			for id := min(maxid, first[rem+1]-1); id >= 0; id-- {
				cur = append(cur, id)
				rec(rem-R[id].size, id)
				cur = cur[:len(cur)-1]
			}
		}
		rec(s-1, first[s]-1)
		first[s+1] = len(R)
	}
}

type tree struct {
	n   int
	adj [32]uint32
}

func (t *tree) add(id, par int) {
	v := t.n
	t.n++
	if par >= 0 {
		t.adj[v] |= 1 << par
		t.adj[par] |= 1 << v
	}
	for _, c := range R[id].ch {
		t.add(c, v)
	}
}

// covered: does the subtree on the vertex set m satisfy the hypothesis of Theorem 3.1?
func covered(adj *[32]uint32, m uint32) bool {
	var J uint32
	for a := m; a != 0; a &= a - 1 {
		v := bits.TrailingZeros32(a)
		if bits.OnesCount32(adj[v]&m) >= 2 {
			J |= 1 << v
		}
	}
	for ch := true; ch; {
		ch = false
		for a := J; a != 0; a &= a - 1 {
			v := bits.TrailingZeros32(a)
			nb := adj[v] & J
			if bits.OnesCount32(nb) == 1 {
				w := bits.TrailingZeros32(nb)
				if bits.OnesCount32(adj[w]&J) <= 2 {
					J &^= 1 << v
					ch = true
				}
			}
		}
	}
	var deg [32]int
	var leaf, big uint32
	for a := J; a != 0; a &= a - 1 {
		v := bits.TrailingZeros32(a)
		deg[v] = bits.OnesCount32(adj[v] & J)
		if deg[v] <= 1 {
			leaf |= 1 << v
		}
		if deg[v] >= 3 {
			big |= 1 << v
		}
	}
	cherry := func(v int) bool { return deg[v] == 3 && bits.OnesCount32(adj[v]&leaf) == 2 }
	wide, okw := 0, true
	for a := big; a != 0; a &= a - 1 {
		v := bits.TrailingZeros32(a)
		nl := adj[v] & J &^ leaf
		if deg[v] >= 4 && bits.OnesCount32(nl) >= 2 {
			wide++
			ok := deg[v] == 4
			if bits.OnesCount32(nl) == 2 {
				x := bits.TrailingZeros32(nl)
				y := bits.TrailingZeros32(nl & (nl - 1))
				if cherry(x) || cherry(y) {
					ok = true
				}
			}
			okw = okw && ok
		}
	}
	return wide == 0 || wide == 1 && okw
}

var onlyPaths bool // known trees: only those whose inner tree is a path

func known(adj *[32]uint32, m uint32) bool {
	if onlyPaths {
		for a := m; a != 0; a &= a - 1 {
			v := bits.TrailingZeros32(a)
			k := 0
			for b := adj[v] & m; b != 0; b &= b - 1 {
				if bits.OnesCount32(adj[bits.TrailingZeros32(b)]&m) >= 2 {
					k++
				}
			}
			if k > 2 {
				return false
			}
		}
		return true
	}
	return covered(adj, m)
}

type solver struct {
	t     *tree
	n     int
	brOK  [32][32]int8 // brOK[v][x]: branch T_x + v known (1 yes, 2 no)
	par   [32]int
	kids  [32]uint32
	c     [32]int
	f0    [32]bool
	istar int // i*(T) or i(T)-1
	root  int
	// configuration
	D    [32]uint32
	crit [32]int
	rel  []int
}

func (s *solver) branch(v, x int) bool {
	if s.brOK[v][x] == 0 {
		m := uint32(1<<v | 1<<x)
		fr := uint32(1 << x)
		for fr != 0 {
			w := bits.TrailingZeros32(fr)
			fr &= fr - 1
			nw := s.t.adj[w] &^ m
			m |= nw
			fr |= nw
		}
		if known(&s.t.adj, m) {
			s.brOK[v][x] = 1
		} else {
			s.brOK[v][x] = 2
		}
	}
	return s.brOK[v][x] == 1
}

func (s *solver) rootAt(r int) {
	s.root = r
	order := []int{r}
	s.par[r] = -1
	for i := 0; i < len(order); i++ {
		v := order[i]
		s.kids[v] = s.t.adj[v]
		if s.par[v] >= 0 {
			s.kids[v] &^= 1 << s.par[v]
		}
		s.c[v] = bits.OnesCount32(s.kids[v])
		for b := s.kids[v]; b != 0; b &= b - 1 {
			w := bits.TrailingZeros32(b)
			s.par[w] = v
			order = append(order, w)
		}
	}
	for i := len(order) - 1; i >= 0; i-- {
		v := order[i]
		s.f0[v] = s.c[v] == 0
		for k := 1; k <= s.c[v] && !s.f0[v]; k++ {
			mand, poss, ok := 0, 0, true
			for b := s.kids[v]; b != 0; b &= b - 1 {
				x := bits.TrailingZeros32(b)
				if s.c[x] == 0 {
					mand++
					poss++
					continue
				}
				d := s.c[x] < k && s.f0[x]
				e := s.c[x] <= k && s.branch(v, x)
				if !d && !e {
					ok = false
					break
				}
				if d {
					poss++
					if !e {
						mand++
					}
				}
			}
			if ok && mand <= k && k <= poss {
				s.f0[v] = true
			}
		}
	}
}

type job struct {
	v      int
	forced bool
}

func (s *solver) enum(stack []job) bool {
	if len(stack) == 0 {
		return s.schedule()
	}
	j := stack[len(stack)-1]
	rest := stack[:len(stack)-1]
	v := j.v
	s.rel = append(s.rel, v)
	defer func() { s.rel = s.rel[:len(s.rel)-1] }()
	var leaves, inner uint32
	for b := s.kids[v]; b != 0; b &= b - 1 {
		x := bits.TrailingZeros32(b)
		if s.c[x] == 0 {
			leaves |= 1 << x
		} else {
			inner |= 1 << x
		}
	}
	// no critical edge from v
	for sub := inner; ; sub = (sub - 1) & inner {
		D := leaves | sub
		k := bits.OnesCount32(D)
		ok := k > 0
		for b := inner; b != 0 && ok; b &= b - 1 {
			x := bits.TrailingZeros32(b)
			if sub>>x&1 == 1 {
				ok = s.c[x] < k
			} else {
				ok = s.c[x] <= k && s.branch(v, x)
			}
		}
		if ok {
			ns := append([]job(nil), rest...)
			for b := sub; b != 0; b &= b - 1 {
				x := bits.TrailingZeros32(b)
				if !s.f0[x] {
					ns = append(ns, job{x, false})
				}
			}
			s.D[v] = D
			s.crit[v] = -1
			if s.enum(ns) {
				return true
			}
		}
		if sub == 0 || j.forced {
			break
		}
	}
	// a critical edge from v
	if v != s.root {
		cx := -1
		for b := inner; b != 0; b &= b - 1 {
			x := bits.TrailingZeros32(b)
			if s.c[x] >= s.c[v] {
				if cx >= 0 {
					return false
				}
				cx = x
			}
		}
		if cx < 0 {
			return false
		}
		ns := append([]job(nil), rest...)
		for b := inner; b != 0; b &= b - 1 {
			x := bits.TrailingZeros32(b)
			if x != cx && !s.f0[x] {
				ns = append(ns, job{x, false})
			}
		}
		ns = append(ns, job{cx, true})
		s.D[v] = s.kids[v]
		s.crit[v] = cx
		return s.enum(ns)
	}
	return false
}

const inf = 1 << 20

// schedule: is there an order as in condition (3)? The jobs are the maximal chains of critical edges
// and the other seats, the processing time of a seat v is d(v). From the end to the beginning, place
// among the jobs without open successors one with the latest deadline (Lawler's rule).
func (s *solver) schedule() bool {
	var blk [32]int
	for i := range blk {
		blk[i] = -1
	}
	type B struct{ head, P, dl int }
	var bs []B
	total := 0
	for _, v := range s.rel {
		if p := s.par[v]; p >= 0 && s.crit[p] == v {
			continue
		}
		b := B{head: v, dl: inf}
		off := 0
		for u := v; u >= 0; u = s.crit[u] {
			blk[u] = len(bs)
			if p := s.par[u]; u != v {
				// condition (3): the sum of d over the seats before u is at most lim-1
				lim := s.n - (s.c[u] - s.c[p]) - s.c[p]*s.istar
				if x := lim - 1 - off; x < b.dl {
					b.dl = x
				}
			}
			off += bits.OnesCount32(s.D[u])
		}
		b.P = off
		total += off
		bs = append(bs, b)
	}
	done := make([]bool, len(bs))
	for range bs {
		best := -1
		for i := range bs {
			if done[i] {
				continue
			}
			open := false
			for k := range bs {
				if !done[k] && k != i {
					if p := s.par[bs[k].head]; p >= 0 && blk[p] == i {
						open = true
					}
				}
			}
			if !open && (best < 0 || bs[i].dl+bs[i].P > bs[best].dl+bs[best].P) {
				best = i
			}
		}
		if total-bs[best].P > bs[best].dl {
			return false
		}
		total -= bs[best].P
		done[best] = true
	}
	return true
}

func (t *tree) inner() int {
	k := 0
	for v := 0; v < t.n; v++ {
		if bits.OnesCount32(t.adj[v]) >= 2 {
			k++
		}
	}
	return k
}

// structure: is there a greedy structure as in Theorem 4.7? crit: critical edges are allowed;
// istar: the number used for i*(T) in condition (3)
func structure(t *tree, crit bool, istar int) bool {
	s := &solver{t: t, n: t.n, istar: istar}
	for r := 0; r < t.n; r++ {
		if bits.OnesCount32(t.adj[r]) < 2 {
			continue
		}
		s.rootAt(r)
		if s.f0[r] {
			return true
		}
		if crit {
			s.rel = s.rel[:0]
			if s.enum([]job{{r, false}}) {
				return true
			}
		}
	}
	return false
}

// better: is there a seat s as in the definition of i*(T), so that i*(T) = i(T)-2?
func better(t *tree) bool {
	for v := 0; v < t.n; v++ {
		k, md := 0, 0
		for b := t.adj[v]; b != 0; b &= b - 1 {
			if d := bits.OnesCount32(t.adj[bits.TrailingZeros32(b)]); d >= 2 {
				k++
				md = max(md, d)
			}
		}
		if k > 0 && bits.OnesCount32(t.adj[v]) >= 2 && k >= md {
			return true
		}
	}
	return false
}

func str(t *tree, v, p int) string {
	k, s := 0, ""
	for b := t.adj[v]; b != 0; b &= b - 1 {
		if x := bits.TrailingZeros32(b); x != p {
			k++
			s += str(t, x, v)
		}
	}
	if k == 0 {
		return "."
	}
	return "(" + s + ")"
}

// otter returns the numbers of trees with 0, ..., n vertices: with r(k) the number of rooted trees,
// k r(k+1) is the sum over j of r(k+1-j) times the sum of d r(d) over the divisors d of j, and
// t(n) = r(n) - (sum of r(i) r(n-i) over 0 < i < n, minus r(n/2) for even n)/2
func otter(n int) []int {
	r, t := make([]int, n+2), make([]int, n+1)
	r[1] = 1
	for k := 1; k <= n; k++ {
		s := 0
		for j := 1; j <= k; j++ {
			for d := 1; d <= j; d++ {
				if j%d == 0 {
					s += d * r[d] * r[k+1-j]
				}
			}
		}
		r[k+1] = s / k
	}
	for m := 1; m <= n; m++ {
		s := 0
		for i := 1; i < m; i++ {
			s += r[i] * r[m-i]
		}
		if m%2 == 0 {
			s -= r[m/2]
		}
		t[m] = r[m] - s/2
	}
	return t
}

func main() {
	lo, _ := strconv.Atoi(os.Args[1])
	hi, _ := strconv.Atoi(os.Args[2])
	onlyPaths = len(os.Args) > 3 && os.Args[3] == "path"
	if onlyPaths {
		fmt.Println("known trees: inner tree a path")
	} else {
		fmt.Println("known trees: Theorem 3.1")
	}
	genRooted(hi / 2)
	formula := otter(hi)
	for n := lo; n <= hi; n++ {
		all, out, noCrit, simple, open := 0, 0, 0, 0, 0
		var cur []int
		var show []string
		full := func(t *tree) {
			if known(&t.adj, 1<<t.n-1) {
				return
			}
			out++
			if out == 1 && n == 19 {
				show = append(show, "   not known: "+str(t, 0, -1))
			}
			in := t.inner()
			if structure(t, false, in-1) {
				return
			}
			noCrit++
			if structure(t, true, in-1) {
				return
			}
			simple++
			b := better(t) && structure(t, true, in-2)
			if !b {
				open++
			}
			if simple <= 3 {
				show = append(show, fmt.Sprintf("   not covered with i(T)-1: %s covered with i*(T): %v", str(t, 0, -1), b))
			}
		}
		var rec func(rem, maxid, c4, c5, nl int)
		rec = func(rem, maxid, c4, c5, nl int) {
			if rem == 0 {
				all++
				if nl == 4 {
					c4++
				} else if nl >= 5 {
					c5++
				}
				if !onlyPaths && c5 == 0 && c4 <= 1 {
					return // Theorem 3.1
				}
				t := &tree{n: 1}
				for _, c := range cur {
					t.add(c, 0)
				}
				full(t)
				return
			}
			if maxid == 0 {
				k := len(cur)
				for i := 0; i < rem; i++ {
					cur = append(cur, 0)
				}
				rec(0, 0, c4, c5, nl)
				cur = cur[:k]
				return
			}
			for id := min(maxid, first[rem+1]-1); id >= 0; id-- {
				cur = append(cur, id)
				a := nl
				if id > 0 {
					a++
				}
				rec(rem-R[id].size, id, c4+R[id].c4, c5+R[id].c5, a)
				cur = cur[:len(cur)-1]
			}
		}
		h := (n - 1) / 2
		for s := h + 1; s < 40; s++ { // first[rem+1] beyond h: all ids
			if first[s] == 0 {
				first[s] = first[h+1]
			}
		}
		save := first
		for s := h + 1; s < 40; s++ {
			first[s] = save[h+1]
		}
		rec(n-1, first[h+1]-1, 0, 0, 0)
		first = save
		if n%2 == 0 {
			for a := first[n/2]; a < len(R) && R[a].size == n/2; a++ {
				for b := first[n/2]; b <= a; b++ {
					all++
					t := &tree{}
					t.add(a, -1)
					v := t.n
					t.add(b, -1)
					t.adj[0] |= 1 << v
					t.adj[v] |= 1
					full(t)
				}
			}
		}
		check := "agrees with"
		if all != formula[n] {
			check = "DIFFERS FROM"
		}
		fmt.Printf("n %d trees %d (%s Otter's formula) | not known %d | not covered: without critical edges %d, with i(T)-1 for i*(T) %d, Theorem 4.7 %d\n", n, all, check, out, noCrit, simple, open)
		for _, x := range show {
			fmt.Println(x)
		}
	}
}
