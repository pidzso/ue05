import Mathlib

/-!
For each n = 4, ..., 9 a profile on n agents without a stable cyclic order.
-/

namespace UE05

/-- A profile: agent `x` gives `y` the rank `rank x y`; no two agents get the same rank from `x`.
The value `rank x x` has no meaning and is never used for lists without repetition. -/
structure Profile (α : Type) where
  rank : α → α → ℕ
  inj : ∀ x, Function.Injective (rank x)

namespace Profile

variable {α : Type}

/-- `x` prefers `p` to `q`. -/
def Prefers (P : Profile α) (x p q : α) : Prop := P.rank x p < P.rank x q

/-- The window `(w,x,y,z)` is bad: `x` prefers `z` to `w` and `y` prefers `w` to `z`. -/
def Bad (P : Profile α) (w x y z : α) : Prop := P.Prefers x z w ∧ P.Prefers y w z

/-- No four consecutive members of the list form a bad window. -/
def Good (P : Profile α) : List α → Prop
  | w :: x :: y :: z :: l => ¬ P.Bad w x y z ∧ Good P (x :: y :: z :: l)
  | _ => True

/-- A stable order: every agent exactly once, no bad window. -/
def Stable (P : Profile α) (l : List α) : Prop := l.Nodup ∧ (∀ a, a ∈ l) ∧ P.Good l

/-- A stable cyclic order: every agent exactly once, no bad window among the cyclic windows. -/
def StableCyclic (P : Profile α) (l : List α) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ P.Good (l ++ l.take 3)

instance (P : Profile α) (x p q : α) : Decidable (P.Prefers x p q) :=
  inferInstanceAs (Decidable (_ < _))
instance (P : Profile α) (w x y z : α) : Decidable (P.Bad w x y z) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Profile

open Profile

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

/-- Is there an order `a, b, c, ...` of `a, b, c` and `rem` without a bad window that closes to a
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

/-- The rankings of a profile on 4 agents. -/
def lists4 : Fin 4 → List (Fin 4) :=
  ![[1, 2, 3],
    [0, 3, 2],
    [1, 0, 3],
    [0, 2, 1]]

def profile4 : Profile (Fin 4) := ofLists lists4 (by decide +kernel)

theorem profile4_unstable : ∀ l, ¬ profile4.StableCyclic l :=
  unstable_of_search (by norm_num) profile4
    0x3120230112302103
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_4 : ∃ P : Profile (Fin 4), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile4, profile4_unstable⟩

/-- The rankings of a profile on 5 agents. -/
def lists5 : Fin 5 → List (Fin 5) :=
  ![[1, 2, 3, 4],
    [0, 2, 3, 4],
    [4, 0, 1, 3],
    [2, 0, 1, 4],
    [3, 0, 1, 2]]

def profile5 : Profile (Fin 5) := ofLists lists5 (by decide +kernel)

theorem profile5_unstable : ∀ l, ¬ profile5.StableCyclic l :=
  unstable_of_search (by norm_num) profile5
    0x4032134021034213214032104
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_5 : ∃ P : Profile (Fin 5), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile5, profile5_unstable⟩

/-- The rankings of a profile on 6 agents. -/
def lists6 : Fin 6 → List (Fin 6) :=
  ![[1, 2, 3, 4, 5],
    [5, 4, 3, 2, 0],
    [5, 4, 3, 1, 0],
    [5, 4, 2, 1, 0],
    [5, 3, 2, 1, 0],
    [0, 2, 3, 4, 1]]

def profile6 : Profile (Fin 6) := ofLists lists6 (by decide +kernel)

theorem profile6_unstable : ∀ l, ¬ profile6.StableCyclic l :=
  unstable_of_search (by norm_num) profile6
    0x532140051234015234012534012354432105
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_6 : ∃ P : Profile (Fin 6), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile6, profile6_unstable⟩

/-- The rankings of a profile on 7 agents. -/
def lists7 : Fin 7 → List (Fin 7) :=
  ![[1, 2, 3, 4, 5, 6],
    [6, 5, 4, 3, 2, 0],
    [6, 5, 4, 3, 1, 0],
    [6, 5, 4, 2, 1, 0],
    [6, 5, 3, 2, 1, 0],
    [6, 4, 0, 3, 2, 1],
    [0, 3, 2, 1, 4, 5]]

def profile7 : Profile (Fin 7) := ofLists lists7 (by decide +kernel)

theorem profile7_unstable : ∀ l, ¬ profile7.StableCyclic l :=
  unstable_of_search (by norm_num) profile7
    0x6541230061345201623450126345012364501234655432106
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_7 : ∃ P : Profile (Fin 7), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile7, profile7_unstable⟩

/-- The rankings of a profile on 8 agents. -/
def lists8 : Fin 8 → List (Fin 8) :=
  ![[1, 2, 3, 4, 5, 6, 7],
    [6, 5, 7, 4, 3, 0, 2],
    [1, 7, 5, 6, 3, 4, 0],
    [1, 2, 0, 4, 5, 6, 7],
    [1, 2, 0, 3, 5, 6, 7],
    [2, 3, 4, 7, 0, 6, 1],
    [2, 0, 3, 4, 5, 7, 1],
    [0, 3, 2, 4, 6, 5, 1]]

def profile8 : Profile (Fin 8) := ofLists lists8 (by decide +kernel)

theorem profile8_unstable : ∀ l, ¬ profile8.StableCyclic l :=
  unstable_of_search (by norm_num) profile8
    0x7453126057432061357210646547310265437102132547062013467565432107
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_8 : ∃ P : Profile (Fin 8), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile8, profile8_unstable⟩

/-- The rankings of a profile on 9 agents. -/
def lists9 : Fin 9 → List (Fin 9) :=
  ![[1, 2, 3, 4, 5, 6, 7, 8],
    [8, 3, 2, 7, 6, 5, 0, 4],
    [8, 3, 7, 6, 0, 5, 4, 1],
    [8, 4, 5, 0, 6, 7, 2, 1],
    [2, 1, 3, 0, 5, 6, 7, 8],
    [1, 2, 3, 0, 4, 6, 7, 8],
    [1, 3, 2, 4, 0, 5, 7, 8],
    [2, 1, 3, 4, 0, 6, 5, 8],
    [7, 5, 6, 0, 4, 1, 2, 3]]

def profile9 : Profile (Fin 9) := ofLists lists9 (by decide +kernel)

theorem profile9_unstable : ∀ l, ¬ profile9.StableCyclic l :=
  unstable_of_search (by norm_num) profile9
    0x802147653785632014768531204765842103765482013054218673023561874034571286765432108
    (by decide +kernel) 0 (by decide +kernel)

theorem cycle_unstable_9 : ∃ P : Profile (Fin 9), ∀ l, ¬ P.StableCyclic l :=
  ⟨profile9, profile9_unstable⟩

end UE05

#print axioms UE05.cycle_unstable_4
#print axioms UE05.cycle_unstable_5
#print axioms UE05.cycle_unstable_6
#print axioms UE05.cycle_unstable_7
#print axioms UE05.cycle_unstable_8
#print axioms UE05.cycle_unstable_9
#print axioms UE05.dfs_complete
#print axioms UE05.stableCyclic_from
