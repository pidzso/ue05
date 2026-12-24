package main

// Search for a greedy structure as in Theorem 4.7 whose branches are known trees.
type Options struct {
	base     string // the known trees, see known()
	critical bool   // critical edges are allowed
	better   bool   // condition (3) with i*(T); otherwise with i(T)-1
}

type edge struct{ u, x int } // critical edge, u the parent of x

// a choice of the sets D(v) for the inner seats v of Q (only d(v) is kept) and of the critical edges
type choice struct {
	d    map[int]int
	crit []edge
}

type search struct {
	o     Options
	t     Tree
	par   []int
	ch    [][]int
	br    map[int]bool // the branches that have been tested
	istar int          // i*(T) or i(T)-1
}

func hasStructure(t Tree, o Options) bool {
	in, better := 0, false
	for v := range t {
		if len(t[v]) < 2 {
			continue
		}
		in++
		k, md := 0, 0 // neighbours of v that are not leaves, and their largest degree
		for _, w := range t[v] {
			if len(t[w]) > 1 {
				k++
				md = max(md, len(t[w]))
			}
		}
		if k >= md {
			better = true
		}
	}
	istar := in - 1
	if o.better && better {
		istar = in - 2
	}
	for r := range t {
		if len(t[r]) > 1 && rooted(t, r, istar, o) {
			return true
		}
	}
	return false
}

func rooted(t Tree, r, istar int, o Options) bool {
	c := &search{o: o, t: t, par: make([]int, len(t)), ch: make([][]int, len(t)), br: map[int]bool{}, istar: istar}
	var rec func(v, p int)
	rec = func(v, p int) {
		c.par[v] = p
		for _, w := range t[v] {
			if w != p {
				c.ch[v] = append(c.ch[v], w)
				rec(w, v)
			}
		}
	}
	rec(r, -1)
	for _, a := range c.below(r, true, false) {
		if c.order(a) {
			return true
		}
	}
	return false
}

func (c *search) c(x int) int { return len(c.ch[x]) }

// branch: is the branch at x, that is T_x with the parent of x as a leaf, a known tree?
func (c *search) branch(x int) bool {
	if c.c(x) == 0 {
		return true
	}
	if r, ok := c.br[x]; ok {
		return r
	}
	b := Tree{nil} // vertex 0 is the parent of x
	var rec func(v, p int)
	rec = func(v, p int) {
		b = addLeaf(b, p)
		id := len(b) - 1
		for _, w := range c.ch[v] {
			rec(w, id)
		}
	}
	rec(x, 0)
	r := known(innerTree(b), c.o.base)
	c.br[x] = r
	return r
}

// below returns the choices for the seats of Q at and below v. If there is one without critical
// edges, it is returned alone. full: v is the lower end of a critical edge, so E(v) is empty.
func (c *search) below(v int, root, full bool) []choice {
	kids := c.ch[v]
	if len(kids) == 0 {
		return []choice{{map[int]int{}, nil}}
	}
	cv := len(kids)
	if !root {
		// a child x with c(x) >= c(v) can neither be in E(v), since then d(v) < c(v), nor be the
		// lower end of a safe edge; so the edge vx must be critical
		var big []int
		for _, x := range kids {
			if c.c(x) >= cv {
				big = append(big, x)
			}
		}
		if len(big) > 1 || (len(big) == 1 && !c.o.critical) {
			return nil
		}
		if len(big) == 1 {
			res := []choice{{map[int]int{v: cv}, []edge{{v, big[0]}}}}
			for _, x := range kids {
				res = product(res, c.below(x, false, x == big[0]))
			}
			return res
		}
	}
	// no critical edge from v
	type kid struct {
		x     int
		canE  bool
		as    []choice // the choices for x in D(v)
		clean bool     // there is one without critical edges
	}
	ks := make([]kid, 0, cv)
	for _, x := range kids {
		k := kid{x: x, canE: c.branch(x), as: c.below(x, false, false)}
		k.clean = len(k.as) == 1 && len(k.as[0].crit) == 0
		ks = append(ks, k)
	}
	lo := 1
	if full {
		lo = cv
	}
	var res []choice
	for d := lo; d <= cv; d++ { // d = d(v)
		must, can := 0, 0 // children whose choice for D(v) is clean: those that must be there, and all
		var dirty []int   // children that can be in D(v), but only with critical edges below
		var need []bool   // such a child cannot be in E(v)
		ok := true
		for i, k := range ks {
			cx := c.c(k.x)
			e := k.canE && cx > 0 && cx <= d && !full // the leaves at v are in D(v)
			D := len(k.as) > 0 && cx <= d-1
			if !e && !D {
				ok = false
				break
			}
			if D && !k.clean {
				dirty = append(dirty, i)
				need = append(need, !e)
				continue
			}
			if D {
				can++
				if !e {
					must++
				}
			}
		}
		if !ok {
			continue
		}
		for m := 0; m < 1<<len(dirty); m++ {
			k := 0
			good := true
			for i := range dirty {
				if m>>i&1 == 1 {
					k++
				} else if need[i] {
					good = false
				}
			}
			if !good || k+must > d || k+can < d {
				continue
			}
			if k == 0 {
				return []choice{{map[int]int{v: d}, nil}}
			}
			a := []choice{{map[int]int{v: d}, nil}}
			for i := range dirty {
				if m>>i&1 == 1 {
					a = product(a, ks[dirty[i]].as)
				}
			}
			res = append(res, a...)
		}
	}
	return res
}

func product(a, b []choice) []choice {
	var r []choice
	for _, x := range a {
		for _, y := range b {
			if len(y.crit) == 0 && len(y.d) == 0 {
				r = append(r, x)
				continue
			}
			d := map[int]int{}
			for k, v := range x.d {
				d[k] = v
			}
			for k, v := range y.d {
				d[k] = v
			}
			r = append(r, choice{d, append(append([]edge{}, x.crit...), y.crit...)})
		}
	}
	return r
}

// order: is there an order of the inner seats of Q as in condition (3)? All orders of the maximal
// chains of critical edges are tried; before a chain only the seats above it are processed.
func (c *search) order(a choice) bool {
	if len(a.crit) == 0 {
		return true
	}
	next := map[int]int{} // u -> x for a critical edge ux
	isx := map[int]bool{}
	for _, e := range a.crit {
		next[e.u] = e.x
		isx[e.x] = true
	}
	var tops []int // upper ends of the chains
	for _, e := range a.crit {
		if !isx[e.u] {
			tops = append(tops, e.u)
		}
	}
	done := map[int]bool{}
	// process v and the chain of critical edges below it; un = number of agents without a seat
	process := func(v, un int, trail *[]int) (int, bool) {
		for {
			done[v] = true
			*trail = append(*trail, v)
			un -= a.d[v]
			x, ok := next[v]
			if !ok {
				return un, true
			}
			w := 1 + un // w(x)
			if w-(c.c(x)-c.c(v)) < c.c(v)*c.istar+1 {
				return un, false
			}
			v = x
		}
	}
	var rec func(left, un int) bool
	rec = func(left, un int) bool {
		if left == 0 {
			return true
		}
		for _, u := range tops {
			if done[u] {
				continue
			}
			var trail, path []int
			for v := c.par[u]; v != -1; v = c.par[v] {
				if _, inQ := a.d[v]; inQ && !done[v] {
					path = append(path, v)
				}
			}
			un2, ok := un, true
			for i := len(path) - 1; i >= 0 && ok; i-- {
				if !done[path[i]] {
					un2, ok = process(path[i], un2, &trail)
				}
			}
			if ok && !done[u] {
				un2, ok = process(u, un2, &trail)
			}
			if ok {
				k := 0
				for _, w := range tops {
					if !done[w] {
						k++
					}
				}
				if rec(k, un2) {
					return true
				}
			}
			for _, v := range trail {
				delete(done, v)
			}
		}
		return false
	}
	return rec(len(tops), len(c.t)-1)
}
