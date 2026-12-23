import Mathlib

/-!
A profile on 12 agents and one further agent `s`, with a set `S` of five agents, in which no good
prefix `s, p_1, ..., p_l` with `p_1, p_2` in `S` and `2 <= l <= 4` has five unplaced agents in both
of its sets `D` and `E`.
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

section sets
variable {α : Type} [Fintype α] [DecidableEq α]

/-- `D`: the unplaced agents `d` for which the window `(w,x,v,d)` is good. -/
def setD (P : Profile α) (A : List α) (w x v : α) : Finset α :=
  Finset.univ.filter fun d => d ∉ A ++ [w, x, v] ∧ ¬ P.Bad w x v d

/-- `E`: the unplaced agents `e` such that `v` prefers `x` to `e`. -/
def setE (P : Profile α) (A : List α) (w x v : α) : Finset α :=
  Finset.univ.filter fun e => e ∉ A ++ [w, x, v] ∧ P.Prefers v x e

end sets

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
  ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    [6, 11, 12, 7, 8, 9, 2, 3, 4, 5, 10, 0],
    [8, 12, 6, 10, 11, 7, 1, 3, 5, 4, 9, 0],
    [12, 11, 0, 6, 2, 1, 5, 4, 9, 7, 10, 8],
    [7, 0, 6, 12, 2, 1, 9, 5, 11, 3, 8, 10],
    [7, 6, 0, 12, 1, 2, 9, 4, 10, 3, 8, 11],
    [7, 10, 12, 11, 9, 3, 4, 2, 5, 1, 8, 0],
    [9, 3, 8, 10, 11, 1, 4, 5, 2, 6, 12, 0],
    [6, 1, 10, 3, 4, 5, 2, 9, 11, 7, 12, 0],
    [11, 6, 2, 8, 5, 3, 4, 1, 12, 10, 7, 0],
    [2, 9, 1, 3, 4, 5, 8, 7, 11, 6, 12, 0],
    [10, 8, 7, 5, 4, 1, 12, 2, 6, 3, 9, 0],
    [8, 10, 7, 9, 5, 4, 11, 2, 3, 6, 1, 0]]

def profile12 : Profile (Fin 13) := ofLists lists12 (by decide +kernel)

/-- The same rankings as one number. -/
def table12 : ℕ :=
  0xc6130294587ab6c0a12834975ba8c167954302b809c3a146527ba827c9054361ba4302c976185b2314a0c86579b3b86a01c7954238b6a027c945101a8b9367c452143a052897c6b21a54309876cbba9876543210c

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
