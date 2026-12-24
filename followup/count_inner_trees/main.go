// Table 3, first program: the trees with n seats that Theorem 3.1 does not cover, and those of them
// without a greedy structure as in Theorem 4.7 whose branches satisfy the hypothesis of Theorem 3.1.
//
// The program lists the trees I that can be inner trees: it adds one leaf at a time and removes
// isomorphic copies by a canonical string. I is the inner tree of a tree with n seats if and only if
// |I| plus the number of leaves of I is at most n. If I is not covered, the other n-|I| seats are
// hung on I as leaves in all ways up to isomorphism, at least one at every leaf of I, and for every
// tree all roots, all sets D(v), all critical edges and all orders are tried.
//
// usage: count_inner_trees nmin nmax [path]
// path: control, the only known trees (and branches) are those whose inner tree is a path.
// Trees are printed as nested brackets of their inner tree; the digit is the number of leaves of T at a seat.
package main

import (
	"fmt"
	"os"
	"runtime"
	"strconv"
)

// innerTrees returns all trees I with i vertices, i = 1, 2, ..., and i + leaves(I) <= n
func innerTrees(n int) [][]Tree {
	lev := []Tree{{nil}}
	out := [][]Tree{nil, lev}
	for i := 2; ; i++ {
		seen := map[string]bool{}
		var nx []Tree
		for _, a := range lev {
			for v := range a {
				b := addLeaf(a, v)
				if i+countLeaves(b) > n {
					continue
				}
				k := canon(b, func(int) byte { return '0' })
				if !seen[k] {
					seen[k] = true
					nx = append(nx, b)
				}
			}
		}
		if len(nx) == 0 {
			return out
		}
		out = append(out, nx)
		lev = nx
	}
}

// spread calls f for all ways, up to isomorphism, to hang L leaves on I, at least one at every leaf
// of I (two if I has one vertex); cnt[v] is the number of leaves at v
func spread(I Tree, L int, f func(cnt []int)) {
	c0 := make([]int, len(I))
	for v := range I {
		if len(I[v]) == 1 {
			c0[v] = 1
		}
		if len(I[v]) == 0 {
			c0[v] = 2
		}
		L -= c0[v]
	}
	if L < 0 {
		return
	}
	cur := [][]int{c0}
	for ; L > 0; L-- {
		seen := map[string]bool{}
		var nx [][]int
		for _, c := range cur {
			for v := range c {
				d := append([]int{}, c...)
				d[v]++
				k := canon(I, func(x int) byte { return byte('A' + d[x]) })
				if !seen[k] {
					seen[k] = true
					nx = append(nx, d)
				}
			}
		}
		cur = nx
	}
	for _, c := range cur {
		f(c)
	}
}

func hang(I Tree, cnt []int) Tree {
	a := make(Tree, len(I))
	for i := range I {
		a[i] = append([]int{}, I[i]...)
	}
	for v := range I {
		for j := 0; j < cnt[v]; j++ {
			a = append(a, []int{v})
			a[v] = append(a[v], len(a)-1)
		}
	}
	return a
}

func main() {
	runtime.GOMAXPROCS(2)
	lo, _ := strconv.Atoi(os.Args[1])
	hi, _ := strconv.Atoi(os.Args[2])
	base, name := "theorem", "Theorem 3.1"
	if len(os.Args) > 3 && os.Args[3] == "path" {
		base, name = "path", "inner tree a path"
	}
	fmt.Println("known trees:", name)
	ins := innerTrees(hi)
	for n := lo; n <= hi; n++ {
		out, noCrit, simple, open := 0, 0, 0, 0
		var show []string
		for i := 1; i < len(ins) && i < n; i++ {
			for _, I := range ins[i] {
				if i+countLeaves(I) > n || known(I, base) {
					continue
				}
				spread(I, n-i, func(cnt []int) {
					out++
					t := hang(I, cnt)
					str := canon(I, func(x int) byte { return byte('0' + cnt[x]) })
					if out == 1 && n == 19 {
						show = append(show, "   not known: "+str)
					}
					if hasStructure(t, Options{base, false, false}) {
						return
					}
					noCrit++
					if hasStructure(t, Options{base, true, false}) {
						return
					}
					simple++
					b := hasStructure(t, Options{base, true, true})
					if !b {
						open++
					}
					if simple <= 3 {
						show = append(show, fmt.Sprintf("   not covered with i(T)-1: %s covered with i*(T): %v", str, b))
					}
				})
			}
		}
		fmt.Printf("n %d not known %d | not covered: without critical edges %d, with i(T)-1 for i*(T) %d, Theorem 4.7 %d\n", n, out, noCrit, simple, open)
		for _, s := range show {
			fmt.Println(s)
		}
	}
}
