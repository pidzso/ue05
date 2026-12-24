package main

import "sort"

// a tree on the vertices 0, 1, ..., given by adjacency lists
type Tree [][]int

func countLeaves(a Tree) int {
	k := 0
	for _, x := range a {
		if len(x) <= 1 {
			k++
		}
	}
	return k
}

// addLeaf returns a copy of a with a new leaf at v
func addLeaf(a Tree, v int) Tree {
	n := len(a)
	b := make(Tree, n+1)
	for i := range a {
		b[i] = append(make([]int, 0, len(a[i])+1), a[i]...)
	}
	b[v] = append(b[v], n)
	b[n] = []int{v}
	return b
}

// canon returns a canonical string of a tree with a byte label at every vertex, rooted at the
// centre (the smaller string if there are two centres)
func canon(adj Tree, lab func(int) byte) string {
	n := len(adj)
	if n == 1 {
		return string([]byte{'(', lab(0), ')'})
	}
	deg := make([]int, n)
	var layer []int
	for v := range adj {
		deg[v] = len(adj[v])
		if deg[v] == 1 {
			layer = append(layer, v)
		}
	}
	left := n
	for left > 2 {
		left -= len(layer)
		var nx []int
		for _, v := range layer {
			for _, w := range adj[v] {
				deg[w]--
				if deg[w] == 1 {
					nx = append(nx, w)
				}
			}
			deg[v] = 0
		}
		layer = nx
	}
	var rec func(v, p int) string
	rec = func(v, p int) string {
		var ss []string
		for _, w := range adj[v] {
			if w != p {
				ss = append(ss, rec(w, v))
			}
		}
		sort.Strings(ss)
		b := []byte{'(', lab(v)}
		for _, s := range ss {
			b = append(b, s...)
		}
		return string(append(b, ')'))
	}
	best := rec(layer[0], -1)
	if len(layer) == 2 {
		if s := rec(layer[1], -1); s < best {
			best = s
		}
	}
	return best
}

// innerTree returns the tree without its leaves (nil if nothing is left)
func innerTree(adj Tree) Tree {
	id := make([]int, len(adj))
	k := 0
	for v := range adj {
		id[v] = -1
		if len(adj[v]) >= 2 {
			id[v] = k
			k++
		}
	}
	r := make(Tree, k)
	for v := range adj {
		if id[v] >= 0 {
			for _, w := range adj[v] {
				if id[w] >= 0 {
					r[id[v]] = append(r[id[v]], id[w])
				}
			}
		}
	}
	return r
}

// known: is a tree with the inner tree I known to have a stable assignment with prescribed agents on
// the leaves? base "theorem": the hypothesis of Theorem 3.1. base "path": only if I is a path.
func known(I Tree, base string) bool {
	n := len(I)
	if base == "path" {
		for _, x := range I {
			if len(x) > 2 {
				return false
			}
		}
		return true
	}
	if n <= 2 {
		return true
	}
	// J: remove a leaf whose neighbour has degree at most 2, as long as there is one
	alive := make([]bool, n)
	deg := make([]int, n)
	for v := range I {
		alive[v] = true
		deg[v] = len(I[v])
	}
	for ch := true; ch; {
		ch = false
		for v := range I {
			if alive[v] && deg[v] == 1 {
				for _, w := range I[v] {
					if alive[w] && deg[w] <= 2 {
						alive[v] = false
						deg[w]--
						deg[v] = 0
						ch = true
						break
					}
				}
			}
		}
	}
	nonleaf := func(v int) []int { // neighbours of v in J that are not leaves of J
		var r []int
		for _, w := range I[v] {
			if alive[w] && deg[w] >= 2 {
				r = append(r, w)
			}
		}
		return r
	}
	cherry := func(v int) bool { return deg[v] == 3 && len(nonleaf(v)) == 1 }
	var wide []int
	for v := range I {
		if alive[v] && deg[v] >= 4 && len(nonleaf(v)) >= 2 {
			wide = append(wide, v)
		}
	}
	if len(wide) == 0 {
		return true
	}
	if len(wide) > 1 {
		return false
	}
	v := wide[0]
	nl := nonleaf(v)
	return deg[v] == 4 || (len(nl) == 2 && (cherry(nl[0]) || cherry(nl[1])))
}
