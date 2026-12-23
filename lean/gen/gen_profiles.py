# python gen/gen_profiles.py : writes Cycles.lean and H12.lean from the rankings below.
# Every profile is checked first by brute force with exact integers.
import itertools as I, os
here=os.path.dirname(os.path.abspath(__file__)); root=os.path.dirname(here)
CYC={4: [[1, 2, 3], [0, 3, 2], [1, 0, 3], [0, 2, 1]],
 5: [[1, 2, 3, 4], [0, 2, 3, 4], [4, 0, 1, 3], [2, 0, 1, 4], [3, 0, 1, 2]],
 6: [[1, 2, 3, 4, 5], [5, 4, 3, 2, 0], [5, 4, 3, 1, 0], [5, 4, 2, 1, 0], [5, 3, 2, 1, 0], [0, 2, 3, 4, 1]],
 7: [[1, 2, 3, 4, 5, 6],
     [6, 5, 4, 3, 2, 0],
     [6, 5, 4, 3, 1, 0],
     [6, 5, 4, 2, 1, 0],
     [6, 5, 3, 2, 1, 0],
     [6, 4, 0, 3, 2, 1],
     [0, 3, 2, 1, 4, 5]],
 8: [[1, 2, 3, 4, 5, 6, 7],
     [6, 5, 7, 4, 3, 0, 2],
     [1, 7, 5, 6, 3, 4, 0],
     [1, 2, 0, 4, 5, 6, 7],
     [1, 2, 0, 3, 5, 6, 7],
     [2, 3, 4, 7, 0, 6, 1],
     [2, 0, 3, 4, 5, 7, 1],
     [0, 3, 2, 4, 6, 5, 1]],
 9: [[1, 2, 3, 4, 5, 6, 7, 8],
     [8, 3, 2, 7, 6, 5, 0, 4],
     [8, 3, 7, 6, 0, 5, 4, 1],
     [8, 4, 5, 0, 6, 7, 2, 1],
     [2, 1, 3, 0, 5, 6, 7, 8],
     [1, 2, 3, 0, 4, 6, 7, 8],
     [1, 3, 2, 4, 0, 5, 7, 8],
     [2, 1, 3, 4, 0, 6, 5, 8],
     [7, 5, 6, 0, 4, 1, 2, 3]]}
# agent -> ranking of the other agents, best first; agent 0 is s, whose ranking is never used
P12={1: [6, 11, 12, 7, 8, 9, 2, 3, 4, 5, 10, 0],
 2: [8, 12, 6, 10, 11, 7, 1, 3, 5, 4, 9, 0],
 3: [12, 11, 0, 6, 2, 1, 5, 4, 9, 7, 10, 8],
 4: [7, 0, 6, 12, 2, 1, 9, 5, 11, 3, 8, 10],
 5: [7, 6, 0, 12, 1, 2, 9, 4, 10, 3, 8, 11],
 6: [7, 10, 12, 11, 9, 3, 4, 2, 5, 1, 8, 0],
 7: [9, 3, 8, 10, 11, 1, 4, 5, 2, 6, 12, 0],
 8: [6, 1, 10, 3, 4, 5, 2, 9, 11, 7, 12, 0],
 9: [11, 6, 2, 8, 5, 3, 4, 1, 12, 10, 7, 0],
 10: [2, 9, 1, 3, 4, 5, 8, 7, 11, 6, 12, 0],
 11: [10, 8, 7, 5, 4, 1, 12, 2, 6, 3, 9, 0],
 12: [8, 10, 7, 9, 5, 4, 11, 2, 3, 6, 1, 0]}
P12[0]=list(range(1,13))

def bad(r,w,x,y,z): return r[x][z]<r[x][w] and r[y][w]<r[y][z]
def ranks(L): return [{**{y:k for k,y in enumerate(R)},x:len(R)} for x,R in enumerate(L)]
log=[]
for n,L in CYC.items():
    assert all(sorted(R)==[j for j in range(n) if j!=i] for i,R in enumerate(L))
    r=ranks(L); st=0
    for q in I.permutations(range(1,n)):
        c=(0,)+q; c+=c[:3]
        st+=not any(bad(r,*c[k:k+4]) for k in range(n))
    log.append(f"cycle n={n}: cyclic orders starting with agent 0: stable {st}"); assert st==0
L12=[P12[i] for i in range(13)]
assert all(sorted(R)==[j for j in range(13) if j!=i] for i,R in enumerate(L12))
r=ranks(L12); tot=good=best=0
for l in (2,3,4):
    for p in I.permutations(range(1,13),l):
        if p[0]>5 or p[1]>5: continue
        tot+=1; q=(0,)+p
        if any(bad(r,*q[k:k+4]) for k in range(l-2)): continue
        good+=1; w,x,v=q[-3:]
        best=max(best,sum(1 for d in range(1,13) if d not in p and not bad(r,w,x,v,d) and r[v][x]<r[v][d]))
log.append(f"profile at 12: sequences {tot}, good prefixes {good}, largest |D and E| {best}"); assert best<5
print("\n".join(log))

steps=open(os.path.join(root,"Steps.lean"),encoding="utf-8").read()
defs=steps[steps.index("/-- A profile: agent `x`"):steps.index("open Profile\n")]
pre=lambda doc:"import Mathlib\n\n/-!\n"+doc+"\n-/\n\nnamespace UE05\n\n"+defs+'''open Profile

/-- The table of ranks as one number in base 16: digit `n*x+y` is the rank that `x` gives `y`. -/
def rk (R n x y : ℕ) : ℕ := (R >>> (4 * (n * x + y))) % 16

/-- Window test on the table. -/
def bd (R n w x y z : ℕ) : Bool :=
  Nat.blt (rk R n x z) (rk R n x w) && Nat.blt (rk R n y w) (rk R n y z)

/-- The profile in which agent `x` ranks the others as in the `x`-th list, best first. -/
def ofLists {n : ℕ} (L : Fin n → List (Fin n)) (h : ∀ x, Function.Injective fun y => (L x).idxOf y) :
    Profile (Fin n) := ⟨fun x y => (L x).idxOf y, h⟩

theorem bd_iff {n : ℕ} (P : Profile (Fin n)) (R : ℕ) (h : ∀ x y : Fin n, P.rank x y = rk R n x y)
    (w x y z : Fin n) : bd R n w x y z = true ↔ P.Bad w x y z := by
  simp [bd, Profile.Bad, Profile.Prefers, h]

'''
def num(L): 
    n=len(L); r=ranks(L); return sum(r[x][y]<<(4*(n*x+y)) for x in range(n) for y in range(n))
def table(L): return "![" + ",\n    ".join("["+", ".join(map(str,R))+"]" for R in L)+"]"

s=pre("For each n = 4, ..., 9 a profile on n agents without a stable cyclic order.")+'''/-- Is there an order `a, b, c, ...` of `a, b, c` and `rem` without a bad window that closes to a
cycle whose first three agents are `f, g, h`? -/
def dfs {n : ℕ} (R : ℕ) (f g h : Fin n) : ℕ → List (Fin n) → Fin n → Fin n → Fin n → Bool
  | 0, _, a, b, c => !bd R n a b c f && (!bd R n b c f g && !bd R n c f g h)
  | k + 1, rem, a, b, c => rem.any fun z => !bd R n a b c z && dfs R f g h k (rem.erase z) b c z

theorem dfs_complete {n : ℕ} (P : Profile (Fin n)) (R : ℕ)
    (hR : ∀ x y : Fin n, P.rank x y = rk R n x y) (f g h : Fin n) :
    ∀ (l rem : List (Fin n)) (a b c : Fin n), l.Perm rem →
      P.Good (a :: b :: c :: (l ++ [f, g, h])) → dfs R f g h l.length rem a b c = true
  | [], rem, a, b, c, _, hg => by
    have h' : ∀ w x y z, ¬ P.Bad w x y z → bd R n w x y z = false := fun w x y z hb => by
      rw [← Bool.not_eq_true, bd_iff P R hR]; exact hb
    simp only [List.length_nil, dfs, h' _ _ _ _ hg.1, h' _ _ _ _ hg.2.1, h' _ _ _ _ hg.2.2.1]
    rfl
  | z :: l, rem, a, b, c, hp, hg => by
    have h1 : bd R n a b c z = false := by
      rw [← Bool.not_eq_true, bd_iff P R hR]; exact hg.1
    simp only [List.length_cons, dfs, List.any_eq_true]
    refine ⟨z, hp.subset (by simp), ?_⟩
    rw [h1, dfs_complete P R hR f g h l (rem.erase z) b c z
      (by simpa using hp.erase z) hg.2]
    rfl

/-- The search over all cyclic orders written from agent `a`. -/
def search {n : ℕ} (R : ℕ) (a : Fin n) : Bool :=
  ((List.finRange n).erase a).any fun b => (((List.finRange n).erase a).erase b).any fun c =>
    dfs R a b c (n - 3) ((((List.finRange n).erase a).erase b).erase c) a b c

theorem good_snoc {α : Type} (P : Profile α) (a b c d : α) (h : ¬ P.Bad a b c d) :
    ∀ X : List α, P.Good (X ++ [a, b, c]) → P.Good (X ++ [a, b, c, d])
  | [], _ => ⟨h, trivial⟩
  | [_], h' => ⟨h'.1, h, trivial⟩
  | [_, y], h' => ⟨h'.1, good_snoc P a b c d h [y] h'.2⟩
  | [_, y, z], h' => ⟨h'.1, good_snoc P a b c d h [y, z] h'.2⟩
  | _ :: y :: z :: t :: X, h' => ⟨h'.1, good_snoc P a b c d h (y :: z :: t :: X) h'.2⟩

/-- A stable cyclic order may be written from its second agent. -/
theorem stableCyclic_rotate {α : Type} (P : Profile α) (a b c d : α) (l : List α)
    (h : P.StableCyclic (a :: b :: c :: d :: l)) : P.StableCyclic (b :: c :: d :: l ++ [a]) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : (b :: c :: d :: l ++ [a]).Perm (a :: b :: c :: d :: l) := List.perm_append_singleton _ _
  refine ⟨hp.nodup_iff.2 h1, fun x => hp.mem_iff.2 (h2 x), ?_⟩
  have h4 : P.Good ((b :: c :: d :: l) ++ [a, b, c]) := h3.2
  have := good_snoc P a b c d h3.1 _ h4
  simpa using this

theorem stableCyclic_from {n : ℕ} (hn : 4 ≤ n) (P : Profile (Fin n)) (a : Fin n) :
    ∀ l1 l2, P.StableCyclic (l1 ++ a :: l2) → ∃ l, P.StableCyclic (a :: l)
  | [], l2, h => ⟨l2, h⟩
  | x :: l1, l2, h => by
    have hlen : (x :: l1 ++ a :: l2).length = n := by
      rw [← List.toFinset_card_of_nodup h.1, Finset.eq_univ_of_forall
        (fun y => List.mem_toFinset.2 (h.2.1 y)), Finset.card_univ, Fintype.card_fin]
    rcases hl : l1 ++ a :: l2 with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
    · simp at hl
    · rw [List.cons_append, hl] at hlen; simp at hlen; omega
    · rw [List.cons_append, hl] at hlen; simp at hlen; omega
    · rw [List.cons_append, hl] at h
      have h' := stableCyclic_rotate P x b c d l h
      rw [← hl] at h'
      exact stableCyclic_from hn P a l1 (l2 ++ [x]) (by simpa using h')

theorem unstable_of_search {n : ℕ} (hn : 4 ≤ n) (P : Profile (Fin n)) (R : ℕ)
    (hR : ∀ x y : Fin n, P.rank x y = rk R n x y) (a : Fin n) (hs : search R a = false) :
    ∀ l, ¬ P.StableCyclic l := by
  intro l h
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (h.2.1 a)
  obtain ⟨l, h⟩ := stableCyclic_from hn P a l1 l2 h
  have hp : (a :: l).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup h.1 (List.nodup_finRange n)).2 (fun x => by simp [h.2.1 x])
  have hlen := hp.length_eq
  rw [List.length_finRange] at hlen
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · have p1 : (b :: c :: l).Perm ((List.finRange n).erase a) := by simpa using hp.erase a
    have p2 : (c :: l).Perm (((List.finRange n).erase a).erase b) := by simpa using p1.erase b
    have p3 : l.Perm ((((List.finRange n).erase a).erase b).erase c) := by simpa using p2.erase c
    have hl : l.length = n - 3 := by simp at hlen; omega
    have hd := dfs_complete P R hR a b c l _ a b c p3 (by simpa using h.2.2)
    rw [hl] at hd
    have : search R a = true := by
      simp only [search, List.any_eq_true]
      exact ⟨b, p1.subset (by simp), c, p2.subset (by simp), hd⟩
    rw [hs] at this
    exact Bool.noConfusion this

'''
for n,L in CYC.items():
    s+=f'''/-- The rankings of a profile on {n} agents. -/
def lists{n} : Fin {n} → List (Fin {n}) :=
  {table(L)}

def profile{n} : Profile (Fin {n}) := ofLists lists{n} (by decide +kernel)

theorem profile{n}_unstable : ∀ l, ¬ profile{n}.StableCyclic l :=
  unstable_of_search (by norm_num) profile{n}
    {hex(num(L))}
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_{n} : ∃ P : Profile (Fin {n}), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile{n}, profile{n}_unstable⟩

'''
s+="end UE05\n\n"+"".join(f"#print axioms UE05.cycle_unstable_{n}\n" for n in CYC)
s+="#print axioms UE05.dfs_complete\n#print axioms UE05.stableCyclic_from\n"
open(os.path.join(root,"Cycles.lean"),"w",encoding="utf-8",newline="\n").write(s)

sets=steps[steps.index("/-- `D`: the unplaced agents `d`"):steps.index("/-- The step: a good prefix")]
t=pre("A profile on 12 agents and one further agent `s`, with a set `S` of five agents, in which no good\nprefix `s, p_1, ..., p_l` with `p_1, p_2` in `S` and `2 <= l <= 4` has five unplaced agents in both\nof its sets `D` and `E`.")
t+='''section sets
variable {α : Type} [Fintype α] [DecidableEq α]

'''+sets+'''end sets

/-- For every profile on `N` agents plus `s` and every 5-set `S` without `s` there is a good prefix
`s, p_1, ..., p_l`, `2 ≤ l ≤ 4`, with `p_1, p_2` in `S` and at least five agents in `D ∩ E`.
The prefix is written `A, w, x, v`. -/
def H (N : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = N + 1 →
    ∀ (P : Profile α) (s : α) (S : Finset α), s ∉ S → S.card = 5 →
      ∃ (A : List α) (w x v : α), (∃ p1 ∈ S, ∃ p2 ∈ S, ∃ l : List α,
          A ++ [w, x, v] = s :: p1 :: p2 :: l ∧ l.length ≤ 2) ∧
        (A ++ [w, x, v]).Nodup ∧ P.Good (A ++ [w, x, v]) ∧
        5 ≤ (setD P A w x v ∩ setE P A w x v).card

/-- The number of agents in `D ∩ E`, counted on the table; `L` holds the placed agents. -/
def cnt {n : ℕ} (R : ℕ) (L : List (Fin n)) (w x v : Fin n) : ℕ :=
  ((List.finRange n).filter fun y =>
    !L.contains y && (!bd R n w x v y && Nat.blt (rk R n v x) (rk R n v y))).length

theorem card_le_cnt {n : ℕ} (P : Profile (Fin n)) (R : ℕ)
    (hR : ∀ x y : Fin n, P.rank x y = rk R n x y) (A : List (Fin n)) (w x v : Fin n) :
    (setD P A w x v ∩ setE P A w x v).card ≤ cnt R (A ++ [w, x, v]) w x v := by
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro y hy
  simp only [setD, setE, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := hy
  have h4 : bd R n w x v y = false := by
    rw [← Bool.not_eq_true, bd_iff P R hR]; exact h2
  have h5 : Nat.blt (rk R n v x) (rk R n v y) = true := by
    rw [← hR, ← hR]; simpa [Profile.Prefers] using h3
  have h6 : (A ++ [w, x, v]).contains y = false := by
    rw [← Bool.not_eq_true, List.contains_iff_mem]; exact h1
  rw [List.mem_toFinset, List.mem_filter, h4, h5, h6]
  exact ⟨List.mem_finRange y, rfl⟩

/-- The rankings; agent 0 is `s`, whose ranking plays no part. -/
def lists12 : Fin 13 → List (Fin 13) :=
  '''+table(L12)+'''

def profile12 : Profile (Fin 13) := ofLists lists12 (by decide +kernel)

/-- The same rankings as one number. -/
def table12 : ℕ :=
  '''+hex(num(L12))+'''

theorem table12_eq : ∀ x y : Fin 13, profile12.rank x y = rk table12 13 x y := by decide +kernel

/-- The set `S`. -/
def five : List (Fin 13) := [1, 2, 3, 4, 5]

theorem check2 : ∀ a ∈ five, ∀ b ∈ five, a ≠ b → cnt table12 [0, a, b] 0 a b < 5 := by
  decide +kernel

theorem check3 : ∀ a ∈ five, ∀ b ∈ five, a ≠ b → ∀ c ∈ List.finRange 13,
    [0, a, b].contains c = false → bd table12 13 0 a b c = false →
      cnt table12 [0, a, b, c] a b c < 5 := by
  decide +kernel

theorem check4 : ∀ a ∈ five, ∀ b ∈ five, a ≠ b → ∀ c ∈ List.finRange 13,
    [0, a, b].contains c = false → bd table12 13 0 a b c = false → ∀ d ∈ List.finRange 13,
      [0, a, b, c].contains d = false → bd table12 13 a b c d = false →
        cnt table12 [0, a, b, c, d] b c d < 5 := by
  decide +kernel

/-- In `profile12` with `s = 0` and `S = {1, ..., 5}` no such prefix exists. -/
theorem profile12_fails (A : List (Fin 13)) (w x v a b : Fin 13) (l : List (Fin 13))
    (ha : a ∈ five) (hb : b ∈ five) (hA : A ++ [w, x, v] = 0 :: a :: b :: l) (hl : l.length ≤ 2)
    (hnd : (A ++ [w, x, v]).Nodup) (hg : profile12.Good (A ++ [w, x, v])) :
    (setD profile12 A w x v ∩ setE profile12 A w x v).card < 5 := by
  refine lt_of_le_of_lt (card_le_cnt profile12 table12 table12_eq A w x v) ?_
  have hbd : ∀ p q r t, ¬ profile12.Bad p q r t → bd table12 13 p q r t = false :=
    fun p q r t h => by rw [← Bool.not_eq_true, bd_iff profile12 table12 table12_eq]; exact h
  rw [hA] at hnd hg ⊢
  have hab : a ≠ b := by simp at hnd; tauto
  rcases l with _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
  · have h : A = [] ∧ [w, x, v] = [0, a, b] := List.append_inj' (s₂ := []) hA rfl
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact check2 _ ha _ hb hab
  · have h : A = [0] ∧ [w, x, v] = [a, b, c] := List.append_inj' (s₂ := [0]) hA rfl
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact check3 _ ha _ hb hab _ (List.mem_finRange _)
      (by rw [← Bool.not_eq_true, List.contains_iff_mem]; simp at hnd ⊢; grind) (hbd _ _ _ _ hg.1)
  · have h : A = [0, a] ∧ [w, x, v] = [b, c, d] := List.append_inj' (s₂ := [0, a]) hA rfl
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact check4 _ ha _ hb hab _ (List.mem_finRange _)
      (by rw [← Bool.not_eq_true, List.contains_iff_mem]; simp at hnd ⊢; grind) (hbd _ _ _ _ hg.1)
      _ (List.mem_finRange _)
      (by rw [← Bool.not_eq_true, List.contains_iff_mem]; simp at hnd ⊢; grind) (hbd _ _ _ _ hg.2.1)
  · simp at hl

theorem H12_fails : ¬ H 12 := by
  intro h
  obtain ⟨A, w, x, v, ⟨a, ha, b, hb, l, hA, hl⟩, hnd, hg, h5⟩ :=
    h (Fin 13) (by simp) profile12 0 five.toFinset (by decide) (by decide)
  exact absurd h5 (not_le.2 (profile12_fails A w x v a b l (List.mem_toFinset.1 ha)
    (List.mem_toFinset.1 hb) hA hl hnd hg))

end UE05

#print axioms UE05.profile12_fails
#print axioms UE05.H12_fails
'''
open(os.path.join(root,"H12.lean"),"w",encoding="utf-8",newline="\n").write(t)
