"""Mutation tests: writes changed copies of the Lean files, one change each, into an existing folder.
No copy may compile without an error.
usage: python gen/mutate.py <outdir>"""
import pathlib, sys
here, out = pathlib.Path(__file__).resolve().parent.parent, pathlib.Path(sys.argv[1])
M = [
 ("Spider", "one score", "![0, 1, 1, 4, -1, -1, -4]", "![0, 1, 1, 4, -1, -1, 4]", None),
 ("Spider", "one edge", "(0, 5), (5, 6)]", "(0, 5), (4, 6)]", None),
 ("Star", "no negative score", "if y = x - 1 then -1 else 0", "if y = x - 1 then 0 else 0", None),
 ("Acyclic", "one agent fewer in the set", "(hSc : #{v | 2 \u2264 G.degree v} \u2264 #S) :", "(hSc : #{v | 2 \u2264 G.degree v} \u2264 #S + 1) :", "stable_of_acyclic_set_nonneg"),
 ("Acyclic", "outdegree k allowed", "#{y | r x y} \u2264 k - 1", "#{y | r x y} \u2264 k", "sparse_acyclic_subset"),
 ("Greedy", "two friends allowed", "#{y | x \u2260 y \u2227 s x y = 1} \u2264 1", "#{y | x \u2260 y \u2227 s x y = 1} \u2264 2", "stable_of_outdegree_le_one"),
 ("Greedy", "degree of a child one larger", "G.degree v \u2264 G.degree u - 1", "G.degree v \u2264 G.degree u", "stable_of_decreasing_degrees"),
 ("Bounded", "bound 2", "gain G s \u03c0 u v + gain G s \u03c0 v u \u2264 3 := by\n  have", "gain G s \u03c0 u v + gain G s \u03c0 v u \u2264 2 := by\n  have", "bounded_gain_assignment "),
 ("TwoClass", "sign of the second weight", "then - M 0 1 else 0", "then M 0 1 else 0", None),
 ("Separating", "one leaf fewer", "G.degree x - 1 \u2264 #{l", "G.degree x - 2 \u2264 #{l", "stable_of_separating_seat_connected"),
 ("SpiderNine", "one score", "![0, 4, -4, -1, 4, -4, -4, 1, -4]", "![0, 4, -4, -1, 4, -4, -4, 1, 4]", None),
 ("SpiderSigned", "one score", "![0, 1, 1, -1, 1, -1, -1]", "![0, 1, 1, -1, 1, -1, 1]", None),
 ("Sidon", "one element fewer in the set", "(hScard : #S = 4 * k + 1)", "(hScard : #S = 4 * k)", "sidon_not_stable"),
]
for i, (f, what, a, b, thm) in enumerate(M, 1):
    t = (here / (f + ".lean")).read_text(encoding="utf-8")
    start = t.index("theorem " + thm) if thm else 0
    j = t.index(a, start)
    name = "Mut%02d_%s.lean" % (i, f)
    (out / name).write_text(t[:j] + b + t[j + len(a):], encoding="utf-8", newline="\n")
    print(name, "-", what)
