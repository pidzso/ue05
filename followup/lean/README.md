# Stable seatings on trees: Lean files

Neighbourhood stable assignments of agents to the seats of a graph: existence on classes of trees, a tool for arbitrary graphs, profiles without a stable assignment (the stars, four spiders, and the trees with a seat of almost full degree), and the end of all sequences of blocking exchanges for two classes of agents.

## Files

- `Acyclic.lean`: a set of agents without directed cycle gives a stable assignment; large sets without directed cycle in sparse digraphs.
- `Greedy.lean`: edges at leaves; filling a tree level by level from a root; at most one friend each; decreasing degrees.
- `Separating.lean`: a seat with many leaves separates a tree.
- `Bounded.lean`: scores between 0 and 1, an assignment with bounded gains.
- `TwoClass.lean`: two classes of agents.
- `Star.lean`: the star.
- `Spider.lean`: the tree with seven seats.
- `SpiderNine.lean`: the two trees with nine seats of Table 5.
- `SpiderSigned.lean`: the spider with legs 2, 2, 1, 1 and scores -1, 0, 1.
- `Sidon.lean`: a seat of degree n - 1 - k and a set of integers with different sums.
- `gen/`: `preamble.txt` (the common definitions and first lemmas) and `preamble.py` (writes them into every file), `check_profiles.py` (exact check of the two explicit profiles with its own code), `mutate.py` (the mutation tests).

All Lean files are written by hand, except that the text from `namespace UE05Followup` to `end model` is the same in every file and is put there by `gen/preamble.py`. Each file imports Mathlib only and compiles on its own.

## The central definitions

- Seat graph. `G : SimpleGraph V` on a finite type `V` of seats: a finite simple graph. "Tree" is Mathlib's `G.IsTree` (connected and without cycle), so every statement on trees speaks about a tree as a graph; the root and the parent function occur in proofs only (`exists_parent`).
- Agents and assignments. A type `A` of agents; an assignment is an equivalence `pi : V ~= A` (Mathlib's `Equiv`; the files write the Greek letter and the equivalence sign), seats to agents, that is a bijection. `Fintype.card V = Fintype.card A` says that there are as many agents as seats.
- Scores. `s : A -> A -> R`, `s x y` the score of `x` for `y`. The value `s x x` is never used by a utility. `R` is the real numbers in the statements on scores 0 and 1 and in the two profiles, and any linearly ordered field or linearly ordered commutative group (the real numbers included) elsewhere.
- `utility G s pi x`: "the sum of the scores of x for the agents on adjacent seats", the sum over the neighbours of the seat `pi.symm x`.
- `exchange pi u v`: the assignment after the agents on `u` and `v` have changed places; all other agents stay.
- `Blocks G s pi u v`: `u` and `v` are adjacent, and the agent on `u` and the agent on `v` both have a strictly larger utility in `exchange pi u v` than in `pi`.
- `Stable G s pi`: no pair of seats blocks.
- `others G s pi x v u`: the scores of `x` for the agents on N(v) - u.
- `blocks_iff`: with x on u and y on v, the edge uv blocks iff s_x(N(v)-u) > s_x(N(u)-v) and s_y(N(u)-v) > s_y(N(v)-u). It holds in every graph, triangles included: a common neighbour keeps its seat and counts on both sides, and the partner stays a neighbour. All proofs use this form.
- Friendship digraph: scores 0 and 1, `y` is a friend of `x` if `x != y` and `s x y = 1`.
- `AcyclicOn r S`: the digraph `r` restricted to the members of `S` has no directed cycle (no member leads back to itself along the relation in one or more steps).
- `gain G s pi u v`: utility after the exchange minus utility before, for the agent on `u`; `blocks_iff_gain` says that an edge blocks iff both gains are positive.

## Acyclic.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `blocks_iff` | Section 2, the gains | the form of blocking above (in every file) |
| `stable_of_acyclic_set` | Lemma 2.3 | any graph, scores 0 and 1: if a set of at least as many agents as there are seats of degree at least 2 induces a friendship digraph without directed cycle, a stable assignment exists |
| `stable_of_acyclic_set_nonneg` | Lemma 2.3, more general | the same for scores >= 0, with "score not 0" for "friend" |
| `sparse_acyclic_subset` | Lemma 2.4 | a digraph without loops on m vertices with all outdegrees at most k-1 (k >= 1) has a set of at least m/k vertices without directed cycle |

## Greedy.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `leaf_edge_not_blocks` | Lemma 2.1 | any graph, scores >= 0: an edge with an end of degree one does not block |
| `stable_of_outdegree_le_one` | Proposition 2.2 | every tree, scores 0 and 1, every agent has at most one friend: a stable assignment exists |
| `stable_of_one_positive_score` | Proposition 2.2, more general | the same for scores >= 0 with at most one positive score per agent (for another agent) |
| `stable_of_decreasing_degrees` | Corollary 4.4 | a tree with a seat r, no neighbour of r of larger degree than r, every child of another seat u of degree at most deg u - 1: a stable assignment exists for all scores >= 0. "v is a child of u" is written as: adjacent and at distance one more from r |

## Separating.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `stable_of_separating_seat` | Corollary 4.5 | a tree, scores >= 0, a seat r with at least deg x - 1 leaves for every neighbour x that is not a leaf; if every piece behind such an x has, for the scores of every set of agents of the right size, a stable assignment with any one of them on r, the tree has a stable assignment |
| `stable_of_separating_seat_connected` | Corollary 4.5, more general | the same for every connected graph |

`piece G r x` is r together with all seats that a walk from x reaches without r; in a tree this is the component of x in T - r with r added as a leaf. The hypothesis on the pieces is asked only for the restrictions of the given profile to sets of agents, so the statement for a class of profiles closed under restriction follows from it.

## Bounded.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `bounded_gain_assignment` | Proposition 5.3(a), first sentence | every tree, scores between 0 and 1: an assignment in which on every edge the two gains add up to at most 3 (whatever their signs) |
| `bounded_gain_assignment_binary` | Proposition 5.3(a), second sentence | every tree, scores 0 and 1: an assignment in which in every blocking pair one of the two gains is exactly 1 |

## TwoClass.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `two_class_swaps_end` | Proposition 5.4 | two classes of agents, the score of x for y depends only on the classes of x and y: on every graph there is no infinite sequence of assignments in which each comes from the one before by a blocking exchange (`Step`) |
| `two_class_stable` | Proposition 5.4, consequence | then a stable assignment exists |

## Star.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `star_unstable_profile` | Proposition 10.1 | for every n >= 3 there is a profile of n agents with scores -1, 0, 1 for which no assignment to the star with n seats (`SimpleGraph.starGraph`) is stable |

The profile is `pursuit n`: agents are the residues modulo n, x gives 1 to x+1, -1 to x-1, 0 to all others.

## Spider.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `spider_seven_seats_unstable` | Theorem 10.3, N*(3) >= 8 | there are a tree with 7 seats and maximum degree 3 and a profile of 7 agents with integer scores of absolute value at most 4 for which no assignment is stable |
| `spider_isTree`, `spider_maxDegree` | Theorem 10.3 | the graph `spider` is a tree; its maximum degree is 3 |

`spider` is the centre 0 with the legs 0-1-2, 0-3-4, 0-5-6. In `score` agent x gives agent y the entry number y-x mod 7 of 0, 1, 1, 4, -1, -1, -4. The kernel goes through all 5040 assignments (`all_block`, `decide +kernel`).

## SpiderNine.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `spiderA_unstable` | Theorem 10.3, N*(4) >= 10; Table 5, the row with legs 2,2,2,2 | the graph `spiderA` is a tree with 9 seats and maximum degree 4, and there is a profile of 9 agents with integer scores of absolute value at most 4 for which no assignment on it is stable |
| `spiderB_unstable` | Theorem 10.3, N*(5) >= 10; Table 5, the row with legs 2,2,2,1,1 | the same for the graph `spiderB`, with maximum degree 5 |
| `stable_shift` | | if the scores do not change when one residue is added to both agents, a stable assignment stays stable when this residue is added to every agent |

`spiderA` is the centre 0 with the legs 0-1-2, 0-3-4, 0-5-6, 0-7-8; `spiderB` is the centre 0 with the legs 0-1-2, 0-3-4, 0-5-6 and the leaves 7, 8. In `scoreA` and `scoreB` agent x gives agent y the entry number y-x mod 9 of 0, 4, -4, -1, 4, -4, -4, 1, -4 and of 0, 4, -1, -1, -1, -1, -1, -1, -4. By `stable_shift` it is enough to treat the assignments with agent 0 in the centre. The kernel goes through these 40320 assignments in eight parts for each tree (`blockA_1`, ..., `blockA_8`, `blockB_1`, ..., `blockB_8`, `decide +kernel`).

## SpiderSigned.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `spider_2211_unstable` | the profile after Proposition 10.5 | the graph `spider4` is a tree, and there is a profile of 7 agents with scores -1, 0, 1 for which no assignment on it is stable |
| `spider4_maxDegree` | | its maximum degree is 4 |

`spider4` is the centre 0 with the legs 0-1-2, 0-3-4 and the leaves 5, 6. In `score4` agent x gives agent y the entry number y-x mod 7 of 0, 1, 1, -1, 1, -1, -1. The kernel goes through all 5040 assignments (`all_block4`). Together with `star_unstable_profile` this is the part of Proposition 10.5 that says that the stars and this spider have a profile without a stable assignment; the other part, that the other trees with 4 to 7 seats have none, is not formalized.

## Sidon.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `sidon_unstable_profile` | Proposition 10.2 | let k >= 0, let S be a set of 4k+1 integers in [1, M] such that the sums a+b with a <= b in S are all different, and let n > 2M and n > (k+1)(4k+1)+1; then there is a profile of n agents with the two score values n-1-(4k+1) and -(4k+1) such that no tree with n seats that has a seat of degree n-1-k has a stable assignment |
| `sidon_not_stable` | Proposition 10.2, more general | the same for one assignment on every graph with n seats and a seat v such that at most k seats are neither v nor adjacent to v and at most k neighbours of v are not leaves (integer scores) |
| `tree_counts` | Proposition 10.2, first step | in a tree with a seat v of degree n-1-k, at most k seats are neither v nor adjacent to v, and at most k neighbours of v are not leaves |

The agents are the residues modulo n, and `sidonScore n k S x y` is n-1-(4k+1) if y = x+a for some a in S and -(4k+1) otherwise. The hypothesis "degree n-1-k" is written as `G.degree v + k + 1 = n`.

## Hypotheses that stand for unformalized steps

None. Every hypothesis of the theorems above belongs to the statement it formalizes.

## Not formalized

- Theorem 10.3: the general bound D+2+floor(sqrt(D)/17), which needs Bertrand's postulate and the set of Erdős and Turán in addition to `sidon_unstable_profile`. That N*(3) >= 8, N*(4) >= 10 and N*(5) >= 10 follow from `spider_seven_seats_unstable`, `spiderA_unstable` and `spiderB_unstable` is the definition of N*(D), which has no Lean counterpart here.
- The other five rows of Table 5; the part of Proposition 10.5 that every profile has a stable assignment on the other trees; Proposition 10.6.
- Theorem 4.3 (a greedy structure) beyond its Corollaries 4.4 and 4.5; Theorem 4.7.
- All other statements, among them Theorems A to E.

## Where the proofs differ from the written ones

- `stable_of_acyclic_set`: the agents of the set are not seated one after the other; the assignment is one whose vector of utilities is the largest in the lexicographic order, among those with all other agents on seats of degree at most 1. A blocking exchange would make it larger.
- The filling of a tree from the root (`exists_greedy`) is obtained in the same way, from the largest vector of the scores that each seat's agent receives from the agent on the parent. For at most one friend the seats of a level are filled in this way, too.
- `two_class_swaps_end`: the potential is twice the one of the written proof (a sum over ordered pairs).
- `tree_counts`: that at most k neighbours of v are not leaves is obtained from the sum of the degrees of a tree, 2(n-1), not from an agent behind each such neighbour.
- `sidon_not_stable`: the two gains are computed from the formula (n-1) |T ∩ L| - (4k+1) |T| for the sum of the scores of an agent over a set T of agents, where L is the set of agents that it likes; the written proof uses that the scores of an agent add up to 0.
- `spiderA_unstable`, `spiderB_unstable`: only the assignments with agent 0 in the centre are listed; the others are reduced to these by adding a residue to every agent.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the ten `.lean` files into a folder `R/ue05-followup` of a Lake project with these versions. From the root of that project run `lake env lean R/ue05-followup/Acyclic.lean`, and the same for the other nine files. Each must end with exit status 0 and no error; the output is one line per `#print axioms` command, each with the axioms propext, Classical.choice, Quot.sound only: 4 lines for `Acyclic.lean`, 7 for `Greedy.lean`, 4 for `Separating.lean`, 5 for `Bounded.lean`, 3 for `TwoClass.lean`, 2 for `Star.lean`, 5 for `Spider.lean`, 6 for `SpiderNine.lean`, 5 for `SpiderSigned.lean`, 4 for `Sidon.lean`. Run times on a laptop: about 50 seconds per file, `Spider.lean` 90 seconds, `SpiderNine.lean` 5 minutes. No file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and `axiom` occurs only in the commands `#print axioms`.

From this folder, `python gen/check_profiles.py` checks the profiles of `Spider.lean` and `Star.lean` (3 to 7 seats) against all assignments, with controls. `python gen/mutate.py <folder>` writes thirteen changed copies into the existing folder `<folder>`, each with one score, edge, sign or bound changed; none may compile.
