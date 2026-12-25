# Supplementary programs for "Neighbourhood stable seating on trees: friendship graphs, and real scores at bounded degree"

This folder holds the programs, data and Lean files of the paper `ue05-followup.tex`, `ue05-followup.pdf`. Agents are seated on the vertices of a tree, and a seating is stable if no two agents on adjacent seats both gain by exchanging their seats. The paper proves by hand that every friendship graph has a stable assignment on two wide classes of trees (Theorem A, that is Theorem 3.1, with prescribed agents on the leaves, and Theorem C, that is Theorem 4.1), that every large tree of bounded degree has a stable assignment for all real scores (Theorem D), and bounds for the number of queries (Theorem E). With the computer it proves that Theorem 3.1 covers all trees with at most 18 seats (Theorem B(b), Corollary 3.2) and that Theorem 3.1 or Theorem 4.7 covers every tree with at most 25 seats (Theorem B(a), Theorem 4.8, Table 3; Theorem 4.7 is tested only on the trees that Theorem 3.1 does not cover); these computations are about trees only and involve no friendship graph. The small bounds N*(3) >= 8, N*(4) >= 10 and N*(5) >= 10 in Theorem 10.3 rest on the profiles of Table 5 (Proposition 10.4). Propositions 10.5 (scores -1, 0, 1, trees with 4 to 7 seats) and 10.6 (scores 0, 1, 3, trees with at most 9 seats) are proved by computation. Example 5.2 is a cycle of twelve swaps.

The first paper is in the folder above; its programs are not needed here. The licence is the one of the repository, file `LICENSE` one level up.

**Requirements.** Python 3 with networkx, python-sat, ortools and numpy; the commands were run with Python 3.14.11, networkx 3.7, python-sat 1.9.dev25, ortools 9.15.6755 and numpy 2.5.5. `explicit_checks.py` needs Python only. Go 1.27 or later, standard library only; the commands were run with Go 1.27.5. The solvers Glucose 4 and CaDiCaL 1.5.3 come with python-sat, CP-SAT with ortools. Run every command from this folder; the output goes to the screen. Every search is single-threaded. Run times are from a Windows laptop at low priority. A run passes when its output has the expected text; the exit code is not the test (all commands, the controls included, end with exit code 0). Rows marked "Control, must fail" run the same check on a changed input, and there the output must show the failure. Profiles that a solver finds, and the numbers of profiles and assignments that a search uses, can differ with the version of the solver.

**Two programs for one statement.** Table 3, Proposition 10.5 and Proposition 10.6 are each computed by two programs that share no code. `count_inner_trees` grows the trees that can be inner trees leaf by leaf, removes isomorphic copies, hangs leaves on those that Theorem 3.1 does not cover, and tries all orders in condition (3) of Theorem 4.7; `count_all_trees` builds all trees with n seats from the centroid and finds the order by a rule for deadlines. `signed_scores.py` gives the inequalities to a constraint solver; `signed_scores_second.py` translates them into clauses for a satisfiability solver. `scores_013.py` and `scores_013_second.py` both add assignments step by step; they differ in the clauses, the search for stable assignments, the solver, and in that the second one restricts the names of the agents. All four programs for Propositions 10.5 and 10.6 take the list of the trees with n seats from `networkx.nonisomorphic_trees`, and the two for Proposition 10.5 take the automorphisms from networkx, too; the solvers Glucose and CaDiCaL both come with python-sat. The results that every profile has a stable assignment depend on the correctness of the solvers; no certificates that can be checked without a solver are produced.

**Notation.** In the output of the counting programs "not known" means not covered by Theorem 3.1. The three numbers after "not covered" are the last three rows of Table 3: greedy structures without critical edges, Theorem 4.7 with i(T)-1 in place of i*(T), and Theorem 4.7. Trees are printed as nested brackets, a bracket for a seat with its children inside. `count_all_trees` prints a point for a leaf; `count_inner_trees` prints the inner tree, and the digit in a bracket is the number of leaves at that seat. A spider with legs 2,2,1,1 is a centre with two paths of two seats and two leaves.

## Theorem B: trees with at most 25 seats (Corollary 3.2, Theorem 4.8, Table 3, Example 4.9)

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 3, Theorem 4.8, Corollary 3.2 | first program, n = 3 to 25: rows 2 to 5 of Table 3, zeros for n < 18, the tree with 19 seats, the tree with 25 seats | `go -C count_inner_trees run . 3 25` | `n 18 not known 0`; `n 19 not known 1`; `n 24 not known 18298 ... without critical edges 365, with i(T)-1 for i*(T) 0, Theorem 4.7 0`; `n 25 not known 87969 ... without critical edges 2273, with i(T)-1 for i*(T) 1, Theorem 4.7 0`; `covered with i*(T): true` | 19 s |
| Table 3 | **Control, must fail.** first program, the only known trees and branches are those whose inner tree is a path: trees stay open, 1 for n = 10, 3 for n = 11 and 536 for n = 15 with i(T)-1 (1, 1 and 387 with i*(T)) | `go -C count_inner_trees run . 4 15 path` | `n 10 ... with i(T)-1 for i*(T) 1, Theorem 4.7 1`; `n 11 ... with i(T)-1 for i*(T) 3, Theorem 4.7 1`; `n 15 ... with i(T)-1 for i*(T) 536, Theorem 4.7 387` | 2 s |
| Table 3, Theorem 4.8, Corollary 3.2 | second program, n = 3 to 25: all rows of Table 3; the numbers of trees are compared with Otter's formula | `go -C count_all_trees run . 3 25` | `n 18 trees 123867 (agrees with Otter's formula) \| not known 0`; `n 19 trees 317955 ... not known 1`; `n 25 trees 104636890 (agrees with Otter's formula) \| not known 87969 \| not covered: without critical edges 2273, with i(T)-1 for i*(T) 1, Theorem 4.7 0`; `covered with i*(T): true` (`DIFFERS FROM` is a failure) | 14 s |
| Table 3 | **Control, must fail.** second program, the same restriction to paths | `go -C count_all_trees run . 4 15 path` | the same numbers as for the first program: `n 10 ... with i(T)-1 for i*(T) 1, Theorem 4.7 1`; `n 11 ... 3, Theorem 4.7 1`; `n 15 ... 536, Theorem 4.7 387` | under 1 s |
| Example 4.9, Corollary 3.2 | the tree with 25 seats is the one that the programs print, and its greedy structure has the properties (1) to (3) with i*(T) = 14; the tree with 19 seats described in the proof of Corollary 3.2 is the one that the programs print, and Theorem 3.1 does not apply to it | `python explicit_checks.py trees` | `the tree printed for n = 25: True`; `edges that are not safe: p1-p1' a1-a1' a2-a2' \| all critical: True`; `i(T)-2 = 14 \| w(p1') = 19, needed 15: True; w(a1') = 17, needed 15: True; w(a2') = 15, needed 15: True`; `the tree printed for n = 19: True`; `hypothesis of Theorem 3.1: False` | under 1 s |
| Example 4.9, Corollary 3.2 | **Control, must fail.** in the same run condition (3) with i(T)-1 = 15 fails at the last critical edge; for a similar tree with 18 seats the hypothesis of Theorem 3.1 holds, so the test does not always say no | `python explicit_checks.py trees` | `control, i(T)-1 = 15 ... w(a2') = 15, needed 16: False`; after `control, one path to a cherry shortened, seats 18`: `hypothesis of Theorem 3.1: True` | under 1 s |

## Theorem D, second part: Table 5, Proposition 10.4 and Theorem 10.3; Proposition 10.1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 5, Proposition 10.4 | the eight profiles of `data/spider_profiles.txt` are those of the paper, and none of the n! assignments is stable | `python explicit_checks.py table` | `Table 5: rows in the paper 8 equal to the data file: True`; in each line `spider ...` the text `stable 0`, for example `spider 2 2 2 2 \| seats 9 largest degree 4 \| f 4 -4 -1 4 -4 -4 1 -4 \| assignments 362880 stable 0` | 16 s |
| Theorem 10.3, the bounds for D = 3, 4, 5 | the largest tree of Table 5 with this degree | `python explicit_checks.py table` | `N*(3) >= 8`; `N*(4) >= 10`; `N*(5) >= 10` | 16 s |
| the profile after Proposition 10.5 | the same check, legs 2,2,1,1 | `python explicit_checks.py table` | `profile after Proposition 10.5 equal to the data file: True`; `spider 2 2 1 1 \| seats 7 largest degree 4 \| f 1 1 -1 1 -1 -1 \| assignments 5040 stable 0` | 16 s |
| Proposition 10.1 | the profile of the proof on the stars with 3 to 8 seats (the proof by hand covers all n) | `python explicit_checks.py table` | `star, seats 3 assignments 6 stable 0`; `star, seats 8 assignments 40320 stable 0` | 16 s |
| the rows above | **Control, must fail.** in the same run the last value of each profile is replaced by 0: there are stable assignments | `python explicit_checks.py table` | `control, last value 0: assignments 5040 stable 630`; `control, last value 0: assignments 362880 stable 23328`; no control line ends with `stable 0` | 16 s |
| N*(3) >= 8, Proposition 10.1 | the profiles of the Lean files `Spider.lean` and `Star.lean` (3 to 7 seats), read from the Lean text, with own controls | `python lean/gen/check_profiles.py` | `spider, 7 seats: stable assignments 0`; `control, last score 4 instead of -4: stable assignments 672`; `star, 7 seats: stable assignments 0` | under 1 s |

## Example 5.2: blocking swaps can cycle

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Example 5.2, Figure 3 | the tree and the 27 friendships of `data/exchange_cycle.txt` are those of Figure 3; each of the twelve swaps is blocking, and the last one restores the first assignment | `python explicit_checks.py cycle` | `Figure 3: edges 9 equal to the data file: True`; `Figure 3: friendships 27 equal to the data file: True`; `blocking swaps 12 of 12, back at the first assignment: True` | under 1 s |
| Example 5.2 | **Control, must fail.** in the same run one friendship is left out | `python explicit_checks.py cycle` | `some swap is no longer blocking for 24 of 27 friendships` | under 1 s |

## Proposition 10.5: scores -1, 0, 1

Each of the two programs decides all trees with 4, 5, 6 and 7 seats.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 10.5 | first program (CP-SAT), 4, 5, 6 and 7 seats. Control in the same run: for the trees that fail a profile is found, and all n! assignments are tried directly | `python signed_scores.py 4 5 6 7` | `n 4 trees 2, with a profile without a stable assignment: star`; `n 5 trees 3, ...: star`; `n 6 trees 6, ...: star`; `n 7 trees 11, with a profile without a stable assignment: spider 2,2,1,1; star`; `direct enumeration: stable assignments: 0` five times | 2 min |
| Proposition 10.5 | second program (CaDiCaL), 4, 5, 6 and 7 seats, with the same control | `python signed_scores_second.py 4 5 6 7` | `n 4 trees 2 with a profile without a stable assignment: 1 \| legs 1,1,1`; `n 6 trees 6 with a profile without a stable assignment: 1 \| legs 1,1,1,1,1`; `n 7 trees 11 with a profile without a stable assignment: 2 \| legs 2,2,1,1 legs 1,1,1,1,1,1`; `direct enumeration: stable assignments: 0` five times | 20 s |

## Proposition 10.6: scores 0, 1, 3

Trees with at most 3 seats have no edge between two inner seats, so no edge blocks (Lemma 2.1).

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 10.6 | first program (Glucose), 4 to 7 seats | `python scores_013.py trees 4 5 6 7` | `n 4 trees 2, every profile has a stable assignment: 2`; `n 7 trees 11, every profile has a stable assignment: 11` | under 1 s |
| Proposition 10.6 | first program, 8 and 9 seats | `python scores_013.py trees 8 9` | `n 8 trees 23, every profile has a stable assignment: 23`; `n 9 trees 47, every profile has a stable assignment: 47` | 4 min |
| Proposition 10.6 | **Control, must fail.** first program on the cycle with 4 seats: a profile without a stable assignment is found, and all assignments are tried directly | `python scores_013.py graph 0-1,1-2,2-3,3-0 0,1,3` | `PROFILE`; `direct enumeration: stable assignments: 0` | under 1 s |
| Proposition 10.6 | second program (CaDiCaL), 4 to 9 seats | `python scores_013_second.py trees 4 5 6 7 8 9` | `n 4 trees 2, every profile has a stable assignment: 2`; `n 8 trees 23, every profile has a stable assignment: 23`; `n 9 trees 47, every profile has a stable assignment: 47` (lines that start with `c ` come from the solver and are not part of the result) | 66 s |
| Proposition 10.6 | **Control, must fail.** second program on the cycles with 4 and 5 seats, and on the star with 4 seats and scores -1, 0, 1 | `python scores_013_second.py control` | `cycle with 4 seats, scores 0,1,3: SAT`; `cycle with 5 seats, scores 0,1,3: SAT`; `star with 4 seats, scores -1,0,1: SAT`; `direct enumeration, all edges: stable assignments: 0` three times | under 1 s |

The rest of the paper is proved by hand. In particular Theorems 3.1, 4.1, 4.3 and 4.7, on which the counts of Table 3 rest, Theorems 5.1 and 6.1, the first bound of Theorem 10.3, and Theorems 10.7 and 10.9 use no computation.

## Folders and files

- `ue05-followup.tex`, `ue05-followup.pdf`: the paper.
- `count_inner_trees`, `count_all_trees`: the Go programs for Table 3, each with its source and `go.mod`. In the first one `tree.go` has the trees and the hypothesis of Theorem 3.1, `structure.go` the search for a greedy structure as in Theorem 4.7, `main.go` the enumeration.
- `explicit_checks.py`: Table 5, Theorem 10.3 for D = 3, 4, 5, Proposition 10.1, Example 4.9, Example 5.2 and the tree of Corollary 3.2. It reads the two data files and compares them with `ue05-followup.tex`.
- `data/spider_profiles.txt`: the profiles of Table 5 and the one after Proposition 10.5. `data/exchange_cycle.txt`: the tree, the friendship graph and the swaps of Example 5.2.
- `signed_scores.py`, `signed_scores_second.py`: Proposition 10.5. `scores_013.py`, `scores_013_second.py`: Proposition 10.6.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 11: `Acyclic.lean` (Lemmas 2.3 and 2.4), `Greedy.lean` (Lemma 2.1, Proposition 2.2 and Corollary 4.4), `Separating.lean` (Corollary 4.5), `Bounded.lean` (Proposition 5.3(a)), `TwoClass.lean` (Proposition 5.4), `Star.lean` (Proposition 10.1), `Sidon.lean` (Proposition 10.2), `Spider.lean` (N*(3) >= 8 in Theorem 10.3), `SpiderNine.lean` (N*(4) >= 10 and N*(5) >= 10 in Theorem 10.3, the two rows with nine seats of Table 5) and `SpiderSigned.lean` (the profile after Proposition 10.5). `lean/README.md` states what each theorem says, what is not formalized, the versions, and how to check the files; `lean/gen` holds the common definitions, the check of the two profiles and the mutation tests.

## Exact arithmetic

Trees, scores and counts are integers, and every search is a finite enumeration, a propositional formula or a constraint problem with integer variables. No program uses floating point except for run times and, in `scores_013_second.py`, for random numbers that are sorted to get random assignments; a stable assignment found in this way is recognised by integer arithmetic, and if no random assignment is stable, all are tried. The constraint solver CP-SAT may use floating point inside; its negative answers are confirmed by the second program.
