# Supplementary programs for "Neighbourhood stable seating on a path: at most 22 agents, or sufficiently many"

This folder holds the programs, data and Lean files of the paper `ue05.tex`, `ue05.pdf`. Agents rank each other, and an order of the agents on a path or cycle is stable if no two adjacent agents both gain by exchanging their seats. The paper proves by hand that for all large n a stable order exists on the cycle and on the path, for arbitrary real scores on the path, and with a prescribed start (Theorem A), and that every multigraph without isolated vertices has a neighbourhood stable assignment for all non-negative scores once its edges are replaced by sufficiently long paths (Theorem B). With the computer it proves that a stable order with a prescribed first agent exists for n <= 19 and a stable order for n <= 22 (Theorem C; the computed parts are Proposition 8.1 and the searches of Table 2, which give Theorem 8.2, T(18) and T(19)). Theorem D shows that a positive answer for all n would follow from a finite statement, which is not decided; the profile of Proposition 8.3 shows that H(12) is false. Theorem E gives profiles without a stable cyclic order for n = 4 to 9 and, on the path with real scores, instances without a stable order for n = 3, 4, 5 and none for n = 6 to 9. Proposition 9.2 treats trees on at most 8 vertices, Proposition 9.4 swaps at distance at most two, Proposition 10.3 tournaments in place of rankings. The remark after Proposition 6.10 rests on three profiles for n = 9, 12, 15.

**Requirements.** Python 3 with python-sat, networkx, scipy and numpy (the last three only for the two tree programs); the commands were run with Python 3.14.11, python-sat 1.9.dev25, networkx 3.7, scipy 1.18.1 and numpy 2.5.5. Go 1.27 or later, standard library only; the commands were run with Go 1.27.5. The solvers CaDiCaL (1.5.3 and 1.9.5, named `cadical153` and `cadical195`) and Glucose (4, named `glucose4`) are those that come with python-sat. Run every command from this folder; the output goes to the screen. Every program is single-threaded, except `step_search_cases.py`, which runs two cases at a time in two processes. Run times are from a Windows laptop at low priority. A run passes when its output has the expected text; the exit code is not the test. Where a row quotes the output only for some of the parameters of its command, the lines for the other parameters must give the verdict that the column `What is checked` states. Rows marked "must fail" are controls: the statement is false for the given parameters, or the input is changed, and the program must report a profile, an instance or a gap (in the row of `order_search.py path 1 5 6 7`: that there is no profile). In the expected output three dots stand for text that is left out. The profiles and instances that a solver returns, and the counts derived from them, may differ between solver builds; the verdict lines do not. Of the controls, `row_split.py 11 5 4 const:0.0.5 shuffle` ends with exit code 1; every other command, the other controls included, ends with exit code 0.

**Two programs for one statement.** The programs whose names contain `_second`, with `start_search.py`, repeat or complement a search of another program. For every search with a negative outcome (no profile, no instance) two programs that share no code are given: `direct_K.py` and `direct_K_second.py`; `direct_shapes.py` and `direct_shapes_second.py`; `step_search.py` with `step_search_cases.py`, and `step_search_second.py`; `row_split.py` with `step_search_cases.py`, and `row_split_second.py`; `start_search.py` and `start_search_second.py`; `order_search.py` or `real_scores.py`, and `order_search_second.py`; `class_search` and `class_search_second`; `tree_search.py` and `tree_search_second.py` (with one exception: the spider with legs 3, 2, 2, for which Lemma 9.3 has a proof by hand, is decided by the second program only); `tournament_search.py` and `tournament_search_second.py`. For K_3(N), T(18), T(19), the orders of Theorem E(b) and Proposition 9.4(a), and the tournaments, the two programs of a pair build essentially the same formula, so there the second program checks the code and not the encoding; for the other pairs the encoding or the search method differs. `sat_model.py` is a module of `direct_K.py`, `direct_shapes.py`, `step_search.py`, `step_search_cases.py` and `row_split.py`, `second_model.py` of `direct_shapes_second.py`, `step_search_second.py` and `start_search.py`, and `row_split_second.py` of `start_search_second.py`.

**Solvers.** The four statements U(p,q,r;N) of Proposition 8.1, K_3(N) for N <= 8, and all searches of Table 2 except the one for K_7(14) are decided with both CaDiCaL and Glucose. K_3(9) and K_7(14) are decided with CaDiCaL in both programs; for K_7(14) Glucose confirms only a part of the cases (last but one row of that table). No certificates that can be checked without a solver are produced.

**Notation.** Agent 0 is the prescribed first agent s of the paper, S = {1,...,m}. A shape (p,q,r) is written `p.q.r`, and K_m(N) is U(0,0,m;N), shape `0.0.m`. A list `8:0.0.3,7:0.0.3/1.2.2` gives the shapes known for 8 and for 7 unplaced agents; `const:0.0.5` gives the same list for every number of unplaced agents. In `2:5,3:5,4:4` an entry l:t says that K_t(N-l) is known for prefixes of length l. In rankings the best agent comes first.

## Theorem C and Theorem 8.2: Proposition 8.1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 8.1 | K_3(N) for N = 4 to 9, over all orders that start with s and two members of S | `python direct_K.py 3 4 5 6 7 8 9` | `K_3(4) ... HOLDS`; `K_3(9) ... HOLDS`; `K_3(9) orders 30240 HOLDS` | 43 s |
| Proposition 8.1 | **Control, must fail.** the same with a 2-set S in place of a 3-set, N = 4 to 7: a profile is found, and all orders are tried directly | `python direct_K.py 2 4 5 6 7` | `K_2(7) ... FAILS`; `direct enumeration: stable orders of this kind: 0` | under 1 s |
| Proposition 8.1 | second program, K_3(N) for N = 4 to 9, CaDiCaL | `python direct_K_second.py cadical153 3 4 5 6 7 8 9` | `K_3(4) ... UNSAT, holds`; `K_3(9) cadical153 orders 30240 ... UNSAT, holds` | 52 s |
| Proposition 8.1 | second program, K_3(N) for N = 4 to 8, Glucose | `python direct_K_second.py glucose4 3 4 5 6 7 8` | `K_3(8) glucose4 ... UNSAT, holds` | 4 s |
| Proposition 8.1 | **Control, must fail.** second program with a 2-set S, N = 4 to 7 | `python direct_K_second.py cadical153 2 4 5 6 7` | `K_2(7) ... SAT, fails`; `direct search for an order of this kind: None` | under 1 s |
| Proposition 8.1 | all shapes for N = 6 and 7: the minimal ones that hold, among them (1,2,2), (3,1,2) at 6 and (1,2,2), (2,1,2) at 7. Control in the same run: for every maximal shape that fails a profile is printed, and all orders are tried directly | `python direct_shapes.py 6,7` | `N=6 minimal shapes that hold: (0, 0, 3) (1, 2, 2) (3, 1, 2)`; `N=7 minimal shapes that hold: (0, 0, 3) (1, 2, 2) (2, 1, 2)`; `U(2, 1, 2) at N=6 fails`; `direct enumeration: stable orders of this kind: 0` | 24 s |
| Proposition 8.1 | second program, the four statements U, CaDiCaL | `python direct_shapes_second.py cadical153 1.2.2 6 3.1.2 6 1.2.2 7 2.1.2 7` | `U(1.2.2;6) ... U holds`; `U(3.1.2;6) ... U holds`; `U(1.2.2;7) ... U holds`; `U(2.1.2;7) ... U holds` | 2 s |
| Proposition 8.1 | second program, the four statements U, Glucose | `python direct_shapes_second.py glucose4 1.2.2 6 3.1.2 6 1.2.2 7 2.1.2 7` | `U(1.2.2;6) ... U holds`; `U(3.1.2;6) ... U holds`; `U(1.2.2;7) ... U holds`; `U(2.1.2;7) ... U holds` | 3 s |
| Proposition 8.1 | **Control, must fail.** second program, shapes that fail: U(2,1,2;6), U(1,1,2;6), U(1,1,2;7) | `python direct_shapes_second.py cadical153 2.1.2 6 1.1.2 6 1.1.2 7` | `U(2.1.2;6) ... PROFILE EXISTS, U fails`; `U(1.1.2;7) ... PROFILE EXISTS, U fails`; `direct search for an order: None` | under 1 s |

## Theorem C and Theorem 8.2: K_4(10) and K_5(10) to K_5(13), the first four lines of Table 2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 2, K_4(10) | no profile without usable prefix | `python step_search.py 10 0.0.4 4 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `U(0,0,4;10) ... HOLDS` | 48 s |
| Table 2, K_5(10) | no profile without usable prefix | `python step_search.py 10 0.0.5 4 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `U(0,0,5;10) ... HOLDS` | 6 s |
| Table 2, K_5(11) | no profile without usable prefix | `python step_search.py 11 0.0.5 4 9:0.0.3,8:0.0.3,7:0.0.3/1.2.2/2.1.2` | `U(0,0,5;11) ... HOLDS` | 14 s |
| Table 2, K_5(12) | no profile without usable prefix | `python step_search.py 12 0.0.5 4 10:0.0.5,9:0.0.3,8:0.0.3` | `U(0,0,5;12) ... HOLDS` | 29 s |
| Table 2, K_5(13) | the same formula in the cases j = 0 to 8 | `python step_search_cases.py 13 5 4 11:0.0.5,10:0.0.5,9:0.0.3` | `cases without a profile 9 of 9; all cases 0 to 8 covered` | 92 s |
| Table 2 | **Control, must fail.** N = 11 with only K_5 known: a profile exists, and all good prefixes are tried directly | `python step_search.py 11 0.0.5 4 const:0.0.5` | `U(0,0,5;11) from const:0.0.5 FAILS`; `usable prefix: None` (the number of good prefixes before it belongs to the profile that the solver returns; `HOLDS`, `UNDECIDED` or a prefix in place of `None` is a failure) | 1 s |
| Table 2 | **Control, must fail.** the same by cases | `python step_search_cases.py 11 5 4 const:0.0.5` | `case 5 PROFILE`; `usable prefix: None`; `NOT all cases 0 to 6` | 8 s |
| Table 2, K_4(10) | second program, all cases j, CaDiCaL | `python step_search_second.py cadical153 10 4 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `=> all cases without a profile` | 37 s |
| Table 2, K_4(10) | second program, all cases j, Glucose | `python step_search_second.py glucose4 10 4 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `=> all cases without a profile` | 22 s |
| Table 2, K_5(10) | second program, all cases j, CaDiCaL | `python step_search_second.py cadical153 10 5 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `=> all cases without a profile` | 3 s |
| Table 2, K_5(10) | second program, all cases j, Glucose | `python step_search_second.py glucose4 10 5 8:0.0.3,7:0.0.3/1.2.2/2.1.2,6:0.0.3/1.2.2/3.1.2` | `=> all cases without a profile` | 2 s |
| Table 2, K_5(11) | second program, all cases j, CaDiCaL | `python step_search_second.py cadical153 11 5 9:0.0.3,8:0.0.3,7:0.0.3/1.2.2/2.1.2` | `=> all cases without a profile` | 13 s |
| Table 2, K_5(11) | second program, all cases j, Glucose | `python step_search_second.py glucose4 11 5 9:0.0.3,8:0.0.3,7:0.0.3/1.2.2/2.1.2` | `=> all cases without a profile` | 13 s |
| Table 2, K_5(12) | second program, all cases j, CaDiCaL | `python step_search_second.py cadical153 12 5 10:0.0.5,9:0.0.3,8:0.0.3` | `=> all cases without a profile` | 26 s |
| Table 2, K_5(12) | second program, all cases j, Glucose | `python step_search_second.py glucose4 12 5 10:0.0.5,9:0.0.3,8:0.0.3` | `=> all cases without a profile` | 29 s |
| Table 2, K_5(13) | second program, all cases j, CaDiCaL | `python step_search_second.py cadical153 13 5 11:0.0.5,10:0.0.5,9:0.0.3` | `=> all cases without a profile` | 3 min |
| Table 2, K_5(13) | second program, all cases j, Glucose | `python step_search_second.py glucose4 13 5 11:0.0.5,10:0.0.5,9:0.0.3` | `=> all cases without a profile` | 4 min |
| Table 2 | **Control, must fail.** second program with too weak a list, K_5(10) from K_3(8), K_3(7): a profile is printed, and all good prefixes are tried directly | `python step_search_second.py cadical153 10 5 8:0.0.3,7:0.0.3 j=5,0` | `PROFILE ... direct search, usable prefix: None`; `=> a profile exists` | under 1 s |
| Table 2 | **Control, must fail.** second program with too weak a list, K_5(11) from K_5(9), K_5(8): a profile is printed, and all good prefixes are tried directly | `python step_search_second.py cadical153 11 5 9:0.0.5,8:0.0.5 j=6,3` | `PROFILE ... direct search, usable prefix: None`; `=> a profile exists` | under 1 s |
| Table 2 | **Control, must fail.** second program with too weak a list, K_5(12) from K_5(10), K_5(9): a profile is printed, and all good prefixes are tried directly | `python step_search_second.py cadical153 12 5 10:0.0.5,9:0.0.5 j=7,3` | `PROFILE ... direct search, usable prefix: None`; `=> a profile exists` | under 1 s |
| Table 2 | **Control, must fail.** second program with too weak a list, K_5(13) from K_5(11), K_5(10): a profile is printed, and all good prefixes are tried directly | `python step_search_second.py cadical153 13 5 11:0.0.5,10:0.0.5 j=8,4,0` | `PROFILE ... direct search, usable prefix: None`; `=> a profile exists` | under 1 s |

## Theorem 8.2: K_7(14), the fifth line of Table 2

Theorem C does not need this statement. The case j(1) = 7 is split into the 70 row cases of Section 11.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 2, K_7(14) | the cases j(1) = 0 to 6 | `python step_search_cases.py 14 7 4 12:0.0.5,11:0.0.5,10:0.0.4 cases=6,5,4,3,2,1,0` | `cases without a profile 7 of 7; NOT all cases 0 to 7` (case 7 is the next row) | 38 s |
| Table 2, K_7(14) | the case j(1) = 7 in 70 row cases; the command prints one line for each case, and `data/row_split_K7_14.txt` holds these lines for the next two rows | `python row_split.py 14 7 4 12:0.0.5,11:0.0.5,10:0.0.4 largest=7` | `cases 70`; `END all 70 cases refuted` | 9 min |
| Table 2, K_7(14) | the output of the previous row has every case: the list of cases is made again and compared | `python row_split_coverage.py 14 7 7 data/row_split_K7_14.txt` | `cases 70 refuted 70 SAT lines 0 COMPLETE` | under 1 s |
| Table 2, K_7(14) | **Control, must fail.** the same with that output cut after 40 lines | `python row_split_coverage.py 14 7 7 data/row_split_K7_14.txt first=40` | `INCOMPLETE, missing` | under 1 s |
| Table 2, K_7(14) | **Control, must fail.** the row split for N = 11, m = 5 with only K_5 known: a case with a profile, checked directly | `python row_split.py 11 5 4 const:0.0.5 shuffle` | `a profile exists:`; `usable prefix: None` (the number of good prefixes before it belongs to the profile that the solver returns; `END all`, or a prefix in place of `None`, is a failure) | 2 s |
| Table 2, K_7(14) | second program, the cases j(1) = 0 to 6, CaDiCaL | `python row_split_second.py 14 7 2:5,3:5,4:4 enc=sub largest=0,1,2,3,4,5,6` | `END 7 of 7 cases UNSAT` | 80 s |
| Table 2, K_7(14) | second program, the case j(1) = 7 in 70 row cases, CaDiCaL | `python row_split_second.py 14 7 2:5,3:5,4:4 enc=sub first=7` | `cases of this kind: 70 of 734`; `END 70 of 70 cases UNSAT` | 21 min |
| Table 2, K_7(14) | second program, Glucose, a part of the cases only: the first 38 of the 70 row cases | `python row_split_second.py 14 7 2:5,3:5,4:4 solver=glucose4 inc first=7 only=0-37` | `glucose4`; `END 38 of 38 cases UNSAT` | 5 min |
| Table 2, K_7(14) | **Control, must fail.** second program for N = 11, m = 5 with only K_5 known: every case tried has a profile, checked directly | `python row_split_second.py 11 5 2:5,3:5,4:5 first=6 only=0-5` | `direct check OK`; `END 0 of 6 cases UNSAT` | 4 s |

## Theorem C: T(18) and T(19), the last two lines of Table 2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 2, T(18) | T(18) from K_5(13), CaDiCaL | `python start_search.py cadical153 17 4:5` | `no profile: any agent can start on 18 agents` | 2 s |
| Table 2, T(19) | T(19) from K_13(16), K_12(15), K_12(14), K_5(13), CaDiCaL | `python start_search.py cadical153 18 2:13,3:12,4:12,5:5` | `no profile: any agent can start on 19 agents` | 10 s |
| Table 2, T(18) | T(18) from K_5(13), Glucose | `python start_search.py glucose4 17 4:5` | `no profile: any agent can start on 18 agents` | 2 s |
| Table 2, T(19) | T(19) from K_13(16), K_12(15), K_12(14), K_5(13), Glucose | `python start_search.py glucose4 18 2:13,3:12,4:12,5:5` | `no profile: any agent can start on 19 agents` | 9 s |
| Table 2 | **Control, must fail.** 18 agents from K_12(15), K_12(14), K_12(13): the formula has a solution, printed and checked directly | `python start_search.py cadical153 17 2:12,3:12,4:12` | `PROFILE`; `direct search, usable prefix: None` | 28 s |
| Table 2 | fixed profiles: the formula has a solution exactly when a direct search finds no usable prefix (N = 8, prefixes of length 4) | `python start_search.py cadical153 8 4:3 test` | `(True, True): a`, `(False, False): b` in either order and then `} AGREE`, with a, b >= 1 and a + b = 149 (a and b depend on the solver build; `DISAGREE` or a pair of two different values is a failure) | 2 s |
| Table 2 | the same for N = 9, prefixes of length 2 to 5 | `python start_search.py cadical153 9 2:6,3:5,4:4,5:2 test` | `(True, True): a`, `(False, False): b` in either order and then `} AGREE`, with a, b >= 1 and a + b = 122 (a and b depend on the solver build; `DISAGREE` or a pair of two different values is a failure) | 9 s |
| Table 2, T(18) | second program, CaDiCaL | `python start_search_second.py cadical195 17 4:5` | `start on 18 agents ... UNSAT: any agent can start` | 3 s |
| Table 2, T(19) | second program, CaDiCaL | `python start_search_second.py cadical195 18 2:13,3:12,4:12,5:5` | `start on 19 agents ... UNSAT: any agent can start` | 17 s |
| Table 2, T(18) | second program, Glucose | `python start_search_second.py glucose4 17 4:5` | `start on 18 agents ... UNSAT: any agent can start` | 2 s |
| Table 2, T(19) | second program, Glucose | `python start_search_second.py glucose4 18 2:13,3:12,4:12,5:5` | `start on 19 agents ... UNSAT: any agent can start` | 9 s |
| Table 2 | **Control, must fail.** second program, the same weak list | `python start_search_second.py cadical195 17 2:12,3:12,4:12` | `SAT, profile`; `direct search, usable prefix: None` | 26 s |
| Table 2 | second program, fixed profiles as above (N = 8) | `python start_search_second.py cadical195 8 4:3,5:2 test` | `(True, True): a`, `(False, False): b` in either order and then `} AGREE`, with a, b >= 1 and a + b = 200 (a and b depend on the solver build; `DISAGREE` or a pair of two different values is a failure) | 4 s |

## Theorem E

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem E(a) | for n = 4 to 9 a profile without stable cyclic order is found, and all cyclic orders are tried directly | `python order_search.py cycle 1 4 5 6 7 8 9` | `cycle distance 1 n=9 orders=20160 SAT`; `direct enumeration: stable orders: 0` | 3 min |
| Theorem E(a) | **Control, must fail.** the same question on the path, n = 5 to 7: no such profile, so the program does not always report one | `python order_search.py path 1 5 6 7` | `path distance 1 n=7 orders=2520 UNSAT` | under 1 s |
| Theorem E(a) | second program, n = 4 to 9; its profiles differ from those of Table 4 | `python order_search_second.py cycle 4 5 6 7 8 9` | `cycle n=9 orders=20160 SAT ... direct enumeration: stable orders: 0` | 21 s |
| Theorem E(b) | real scores on the path: none for n = 6, 7, 8. Controls in the same run: instances for n = 3, 4, 5, checked directly | `python real_scores.py 3 4 5 6 7 8` | `n 3 orders 3 SAT`; `n 5 orders 60 SAT`; `direct enumeration: stable orders: 0`; `n 6 orders 360 UNSAT`; `n 8 orders 20160 UNSAT` | 8 s |
| Theorem E(b) | none for n = 9 | `python real_scores.py 9` | `n 9 orders 181440 UNSAT` | 6 min |
| Theorem E(b) | second program, n = 3 to 8, with the same controls | `python order_search_second.py real 3 4 5 6 7 8` | `real n=3 orders=3 SAT`; `real n=5 orders=60 SAT`; `direct enumeration: stable orders: 0`; `real n=6 orders=360 UNSAT`; `real n=8 orders=20160 UNSAT` | 8 s |
| Theorem E(b) | second program, n = 9 | `python order_search_second.py real 9` | `real n=9 orders=181440 UNSAT` | 7 min |

## Propositions 9.2, 9.4 and 10.3

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 9.2(b) | trees on 5, 6, 7 vertices that Proposition 9.2(a) does not cover (trees on at most 4 vertices are covered) | `python tree_search.py trees 5 6 7` | `trees on 5 vertices: 3, covered by (a): 2, decided NONE: 1`; `trees on 7 vertices: 11, covered by (a): 3, decided NONE: 8` | 3 s |
| Proposition 9.2(b) | trees on 8 vertices, 18 of the 19 that Proposition 9.2(a) does not cover; the spider with legs 3, 2, 2 (Lemma 9.3) is left out, because the search did not finish on it | `python tree_search.py trees 8 without=3.2.2` | `LEFT OUT: spider with legs 3, 2, 2`; `trees on 8 vertices: 23, covered by (a): 4, decided NONE: 18` | 10 s |
| Proposition 9.2(b) | **Control, must fail.** the 5-cycle has an instance without stable assignment; all assignments are tried directly | `python tree_search.py cycle 5` | `EXISTS (instance without stable assignment, all assignments tried)` | 2 s |
| Proposition 9.2(b) | **Control, must fail.** the same for the complete bipartite graph with 3 + 3 vertices | `python tree_search.py edges 0-3,0-4,0-5,1-3,1-4,1-5,2-3,2-4,2-5` | `EXISTS (instance without stable assignment, all assignments tried)` | 2 s |
| Proposition 9.2(b) | second program, all trees on 5 to 8 vertices, the spider with legs 3, 2, 2 included | `python tree_search_second.py 5 6 7 8` | `trees on 7 vertices: 11, covered by (a): 3, decided UNSAT: 8`; `trees on 8 vertices: 23, covered by (a): 4, decided UNSAT: 19` | 11 s |
| Proposition 9.2(b) | **Control, must fail.** second program on the cycles with 5 and 6 vertices and the complete bipartite graphs with 3 + 3 and 2 + 3 vertices | `python tree_search_second.py control` | `C5 INSTANCE WITHOUT stable assignment, direct enumeration: stable assignments 0`; `K33 INSTANCE WITHOUT stable assignment, direct enumeration: stable assignments 0` | 2 s |
| Proposition 9.4(a) | path, swaps at distance at most two, n = 5 to 8 | `python order_search.py path 2 5 6 7 8` | `path distance 2 n=5 ... UNSAT: every profile has a stable order`; `path distance 2 n=8 ... UNSAT: every profile has a stable order` | 1 s |
| Proposition 9.4(a) | **Control, must fail.** the same on the cycle, n = 5 to 7: a profile is found and checked directly | `python order_search.py cycle 2 5 6 7` | `cycle distance 2 n=7 orders=360 SAT`; `direct enumeration: stable orders: 0` | under 1 s |
| Proposition 9.4(a) | second program | `python order_search_second.py d2path 5 6 7 8` | `d2path n=5 ... UNSAT`; `d2path n=8 orders=20160 UNSAT` | 1 s |
| Proposition 9.4(a) | **Control, must fail.** second program on the cycle, n = 5 to 7 | `python order_search_second.py d2cycle 5 6 7` | `d2cycle n=7 orders=360 SAT, instance without stable order; direct enumeration: stable orders: 0` | under 1 s |
| Proposition 9.4(b), (c) | cycle, all sizes of three classes and all weak orders of the classes, n = 5 to 20: none without stable order for n = 14 to 20. Control in the same run: such instances are found for n = 5 to 13 | `go -C class_search run . 5 20` | `n=5 classes=3 instances=4394 without stable order=140`; `n=13 ... without stable order=6 `; `n=14 ... without stable order=0`; `n=20 classes=3 instances=72501 without stable order=0` | 4 s |
| Proposition 9.4(b), (c) | second program, all 216 strict rankings of the classes for each choice of sizes, with the same control | `go -C class_search_second run . 2 5 20` | `n=5 class profiles 432 without stable order 48`; `n=13 class profiles 3024 without stable order 6`; `n=14 class profiles 3456 without stable order 0`; `n=20 class profiles 7128 without stable order 0` | 1 s |
| Proposition 10.3 | tournaments, n = 4 to 9, orders with first agent 0 | `python tournament_search.py 4 5 6 7 8 9` | `tournaments n=4 ... UNSAT: every profile has a stable order`; `tournaments n=9 orders=40320 UNSAT: every profile has a stable order` | 90 s |
| Proposition 10.3 | **Control, must fail.** only the orders 0, c, d, ... with {c, d} = {1, 2}, n = 5 to 7: a profile is printed and checked directly | `python tournament_search.py first2=1,2 5 6 7` | `SAT: profile without such an order`; `direct enumeration: stable orders of this kind: 0` | under 1 s |
| Proposition 10.3 | second program, n = 4 to 9 | `python tournament_search_second.py start 4 5 6 7 8 9` | `start 4 cadical195 UNSAT (always exists)`; `start 9 cadical195 UNSAT (always exists)` | 5 s |
| Proposition 10.3 | **Control, must fail.** second program, only the orders that start 0, 1, n = 5 to 7 | `python tournament_search_second.py second 5 6 7` | `SAT (no such order)`; `direct enumeration: 0 of the asked orders stable` | under 1 s |

## Tables, matrices, figures and explicit orders of the paper, and the profiles for n = 9, 12, 15

`paper_tables_check.py` reads `ue05.tex` and prints every profile and instance that it reads; it uses no solver. `explicit_orders_check.py` makes two constructions of the paper again and checks every window; it uses no solver, and within the stated ranges it tries every case, none is sampled.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 8.3, Table 3 | all 2020 sequences: the largest number of agents in D and E is 4 | `python paper_tables_check.py` | `Table 3: max \|D&E\|, sequences (4, 2020)` | under 1 s |
| Theorem E(a), Table 4 | n = 4 to 9: no stable cyclic order | `python paper_tables_check.py` | `Table 4 n = 4 stable cyclic orders: 0`; `Table 4 n = 9 stable cyclic orders: 0` | under 1 s |
| Theorem E(b) | the three score matrices: no stable order | `python paper_tables_check.py` | `scores n = 3 stable: 0`; `scores n = 4 stable: 0`; `scores n = 5 stable: 0` | under 1 s |
| Proposition 9.4(b), Table 5 | n = 5 to 13: no stable cyclic word for swaps at distance at most two | `python paper_tables_check.py` | `Table 5 (n, stable at distance two, control: stable for adjacent swaps): [(5, 0, 0), (6, 0, 1), ... (13, 0, 132)]` | under 1 s |
| Lemmas 3.4, 3.5, 5.1, Figures 2, 3 | the finite parts of the proofs for all types: 2304 pairs in Lemma 3.4, 192 cases in Lemma 3.5, the gadgets of Figure 3; the points of Figure 2 are the orders of Lemma 3.5 | `python paper_tables_check.py` | `Lemma 3.5: failing/total (0, 192)`; `Lemma 3.4 (M_1 increasing): failing/total 0 2304`; `figure 2 L2 exact`; `ok where claimed: True` | under 1 s |
| Theorem 10.1, Theorem 10.2 | the profiles D_m for m = 2 to 5 (shortest closing prefix m + 3) and W_n for n = 2 to 5 | `python paper_tables_check.py` | `D_m, m = 5 shortest closing prefix 8 claimed 8`; `W_n, n = 5 (free pairs, good prefixes, order stable) (0, 550, True)` | under 1 s |
| Section 11, Section 10 | the number of row cases for K_7(14) with j(1) = 7, and 22 as the largest number of good orderings of four agents of which one is bad | `python paper_tables_check.py` | `K_7(14): row patterns 70`; `4 agents: most good orderings when one is bad 22` | under 1 s |
| the rows above | **Control, must fail.** in the same run a ranking is reversed, absolute values are taken, only adjacent swaps are allowed, or one rule is used for all types; the counts are not 0 (exceptions: Table 4 for n = 4 and Table 5 for n = 5, where the changed instance has no stable order either) | `python paper_tables_check.py` | `control: (8, 2020)`; `Table 4 n = 9 ... control (agent 1 reversed): 2500`; `scores n = 5 ... control (absolute values): 94`; `control, Case 1 everywhere: 384`; `'H2': (144, 192)` | under 1 s |
| Lemma 7.2 | the order of the proof from s' on, for 7 to 14 unplaced agents: every lambda and eta, every p_3 with at least 5 unplaced agents below it and one above it, every p_1 < p_2 < p_3 and both opinions that p_1, p_2 can share on {s', p_3}. Not checked: windows with an agent before s', which are good by the definition of a state; more agents, which the proof by hand covers | `python explicit_orders_check.py` | `Lemma 7.2, unplaced agents 7 failing/total (0, 80)`; `Lemma 7.2, unplaced agents 14 failing/total (0, 2208)` | 1 s |
| Theorem 10.1 | the stable orders r, 0, ..., 2m and, for every residue i, i, i + 1, ..., i - 1, r in the profiles D_m for m = 2 to 20 | `python explicit_orders_check.py` | `Theorem 10.1, D_m, m = 2 failing/total (0, 6)`; `Theorem 10.1, D_m, m = 20 failing/total (0, 42)` | 1 s |
| the two rows above | **Control, must fail.** in the same run p_1 and p_2 disagree on {s', p_3}, or the agents below p_3 follow in increasing order, or the second half of the order r, 0, ..., 2m is reversed; the counts are not 0 | `python explicit_orders_check.py` | `p1,p2 disagree (1104, 2208)`; `lower agents increasing (552, 2208)`; `m = 20 ... control (second half reversed), bad windows: 1` | 1 s |
| Remark after Proposition 6.10 | searches for a profile without closing prefix of length 4: none for n = 5, and none for n = 6 among the profiles that the program considers (see its header); one for each of n = 9, 12, 15, printed and checked directly | `python closing_prefix_profiles.py search 5 4 6 4 9 4 12 4 15 4` | `n 5 m 4 UNSAT`; `n 6 m 4 UNSAT`; `n 9 m 4 SAT`; `n 12 m 4 SAT`; `n 15 m 4 SAT`; `direct enumeration: closing prefixes of length 4 : 0` | 1 s |
| Remark after Proposition 6.10 | the three profiles of `data/closing_prefix_profiles.txt`, all sequences of length 4 | `python closing_prefix_profiles.py check data/closing_prefix_profiles.txt` | `n 9 sequences of length 4: 3024 closing prefixes among them: 0`; `n 12 sequences of length 4: 11880 closing prefixes among them: 0`; `n 15 sequences of length 4: 32760 closing prefixes among them: 0` | under 1 s |
| Remark after Proposition 6.10 | **Control, must fail.** the same with the ranking of agent 0 reversed | `python closing_prefix_profiles.py check data/closing_prefix_profiles.txt reverse` | `n 9 ... closing prefixes among them: 58`; `n 15 ... closing prefixes among them: 92` | under 1 s |

The rest of the paper is proved by hand. In particular the step from the computed statements to T(n) for n <= 19 and P(n) for n <= 22 is the proof of Theorem C in Section 8.

## Folders and files

- `ue05.tex`, `ue05.pdf`: the paper.
- `direct_*.py`, `step_search*.py`, `row_split*.py`, `start_search*.py`: Proposition 8.1 and Table 2. `sat_model.py` and `second_model.py`: their modules.
- `order_search.py`, `order_search_second.py`, `real_scores.py`: Theorem E and Proposition 9.4(a). `tree_search.py`, `tree_search_second.py`: Proposition 9.2. `tournament_search.py`, `tournament_search_second.py`: Proposition 10.3.
- `class_search`, `class_search_second`: the Go programs for Proposition 9.4(b), (c), each with `main.go` and `go.mod`.
- `closing_prefix_profiles.py`: the remark after Proposition 6.10. `data/closing_prefix_profiles.txt`: its three profiles, one line for each agent (n, the agent, its ranking).
- `data/row_split_K7_14.txt`: the list of the 70 row cases of K_7(14), each with its verdict and time, read by `row_split_coverage.py`.
- `paper_tables_check.py`: the tables, matrices and figures of the paper. `explicit_orders_check.py`: the orders in the proof of Lemma 7.2 and in Theorem 10.1.
- `lean`: the Lean files, see below.
- `followup`: the follow-up paper with its own programs, data and Lean files, see "Follow-up paper" below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 11: `Steps.lean` (the definitions, Lemmas 6.2, 6.3, 6.4, 6.5, 6.8, 6.9, Proposition 6.10, Theorem D(a), and the chain of the proof of Theorem C and Theorem D(b) with the computed statements as hypotheses), `Cycles.lean` (the profiles of Table 4, Theorem E(a), first sentence) and `H12.lean` (Proposition 8.3). `lean/README.md` states what each theorem says, what is not formalized, the versions, and how to check the files; `lean/gen` holds the generator of `Cycles.lean` and `H12.lean` and the mutation tests.

## Exact arithmetic

Rankings, score matrices and counts are integers, and every search is a propositional formula or a finite enumeration. Floating point appears only in the two tree programs, where a linear program looks for scores. It decides nothing: `tree_search.py` rounds its result to integers and checks it with integers, scores by the inequalities and all assignments, and infeasibility by an integer combination of the inequalities; `tree_search_second.py` does the same with exact fractions. If a check failed, the program would stop with an error.

## Follow-up paper

The folder `followup` holds the paper "Neighbourhood stable seating on trees: friendship graphs, and real scores at bounded degree" (`followup/ue05-followup.tex`, `followup/ue05-followup.pdf`) and its supplementary material. It treats trees as seat graphs and cites the paper of this folder. Its programs, data and Lean files are separate from those above; `followup/README.md` lists them with their commands and expected outputs.

## License

The programs and the Lean files, those of the folder `followup` included, are under the MIT license (`LICENSE`). The two papers are not covered by it.
