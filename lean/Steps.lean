import Mathlib

/-!
Neighbourhood stable orders on a path: definitions, the step lemmas and the small cases.
An agent has a strict ranking of the other agents, given by an injective rank function
(smaller rank = preferred).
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

/-- For every profile on `n` agents and every agent `r`, some stable order starts with `r`. -/
def T (n : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ (P : Profile α) (r : α), ∃ l, P.Stable (r :: l)

/-- Every profile on `n` agents has a stable order. -/
def Ex (n : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ P : Profile α, ∃ l, P.Stable l

/-- For every profile on `N` agents plus `s` and every set `S` of `m` agents without `s`, some
stable order starts `s, c, d` with `c` and `d` in `S`. -/
def K (m N : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = N + 1 →
    ∀ (P : Profile α) (s : α) (S : Finset α), s ∉ S → S.card = m →
      ∃ c ∈ S, ∃ d ∈ S, ∃ l, P.Stable (s :: c :: d :: l)

/-- The pair of sets `D, E` has the shape `p.q.r`. -/
def Shape {α : Type} [DecidableEq α] (p q r : ℕ) (D E : Finset α) : Prop :=
  (D \ E).card = p ∧ (E \ D).card = q ∧ (D ∩ E).card = r

/-- The pattern `p.q.r` is unavoidable at `N`. -/
def U (p q r N : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = N + 1 →
    ∀ (P : Profile α) (s : α) (D E : Finset α), s ∉ D → s ∉ E → Shape p q r D E →
      ∃ d ∈ D, ∃ e ∈ E, ∃ l, P.Stable (s :: d :: e :: l)

section basics
variable {α : Type}

theorem prefers_or (P : Profile α) (x : α) {p q : α} (h : p ≠ q) :
    P.Prefers x p q ∨ P.Prefers x q p :=
  lt_or_gt_of_ne (fun e => h (P.inj x e))

theorem Prefers.trans {P : Profile α} {x p q r : α} (h : P.Prefers x p q) (h' : P.Prefers x q r) :
    P.Prefers x p r := Nat.lt_trans h h'

theorem Prefers.asymm {P : Profile α} {x p q : α} (h : P.Prefers x p q) : ¬ P.Prefers x q p :=
  Nat.lt_asymm h

@[simp] theorem good_four (P : Profile α) (w x y z : α) (l : List α) :
    P.Good (w :: x :: y :: z :: l) ↔ ¬ P.Bad w x y z ∧ P.Good (x :: y :: z :: l) := Iff.rfl
@[simp] theorem good_nil (P : Profile α) : P.Good [] := trivial
@[simp] theorem good_one (P : Profile α) (a : α) : P.Good [a] := trivial
@[simp] theorem good_two (P : Profile α) (a b : α) : P.Good [a, b] := trivial
@[simp] theorem good_three (P : Profile α) (a b c : α) : P.Good [a, b, c] := trivial

/-- The profile seen by the members of a subtype. -/
def restrict (P : Profile α) (p : α → Prop) : Profile {a // p a} where
  rank x y := P.rank x y
  inj x _ _ h := Subtype.ext (P.inj x h)

theorem good_restrict (P : Profile α) (p : α → Prop) :
    ∀ l : List {a // p a}, (restrict P p).Good l → P.Good (l.map Subtype.val)
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | [_, _, _], _ => trivial
  | _ :: x :: y :: z :: l, h => ⟨h.1, good_restrict P p (x :: y :: z :: l) h.2⟩

theorem stable_restrict [DecidableEq α] (P : Profile α) (v : α) (W : Finset α)
    {l : List {a // a ∈ insert v W}} (h : (restrict P (· ∈ insert v W)).Stable l) :
    (l.map Subtype.val).Nodup ∧ (∀ a, a ∈ l.map Subtype.val ↔ a = v ∨ a ∈ W) ∧
      P.Good (l.map Subtype.val) := by
  refine ⟨h.1.map Subtype.val_injective, fun a => ?_, good_restrict P _ l h.2.2⟩
  constructor
  · intro ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact Finset.mem_insert.1 b.2
  · intro ha
    exact List.mem_map.2 ⟨⟨a, by simpa using ha⟩, h.2.1 _, rfl⟩

/-- `T` applied to the agents of a finite set. -/
theorem T_on [DecidableEq α] {k : ℕ} (h : T k) (P : Profile α) (v : α) (W : Finset α)
    (hv : v ∉ W) (hW : W.card + 1 = k) :
    ∃ l, (v :: l).Nodup ∧ (∀ a, a ∈ v :: l ↔ a = v ∨ a ∈ W) ∧ P.Good (v :: l) := by
  obtain ⟨l, hl⟩ := h {a // a ∈ insert v W}
    (by rw [Fintype.card_coe, Finset.card_insert_of_notMem hv, hW])
    (restrict P _) ⟨v, Finset.mem_insert_self _ _⟩
  exact ⟨l.map Subtype.val, stable_restrict P v W hl⟩

/-- `U` applied to the agents of a finite set. -/
theorem U_on [DecidableEq α] {p q r N : ℕ} (h : U p q r N) (P : Profile α) (v : α) (W : Finset α)
    (hv : v ∉ W) (hW : W.card = N) (D E : Finset α) (hD : D ⊆ W) (hE : E ⊆ W)
    (hs : Shape p q r D E) :
    ∃ d ∈ D, ∃ e ∈ E, ∃ l, (v :: d :: e :: l).Nodup ∧
      (∀ a, a ∈ v :: d :: e :: l ↔ a = v ∨ a ∈ W) ∧ P.Good (v :: d :: e :: l) := by
  have hc : ∀ X : Finset α, X ⊆ W → (X.subtype (· ∈ insert v W)).card = X.card := by
    intro X hX
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    exact fun a ha => Finset.mem_insert_of_mem (hX ha)
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨d, hd, e, he, l, hl⟩ := h {a // a ∈ insert v W}
    (by rw [Fintype.card_coe, Finset.card_insert_of_notMem hv, hW])
    (restrict P _) ⟨v, Finset.mem_insert_self _ _⟩
    (D.subtype _) (E.subtype _)
    (by simpa using fun h => hv (hD h)) (by simpa using fun h => hv (hE h))
    ⟨by
      rw [← h1, ← hc _ (Finset.sdiff_subset.trans hD)]
      congr 1; ext a; simp, by
      rw [← h2, ← hc _ (Finset.sdiff_subset.trans hE)]
      congr 1; ext a; simp, by
      rw [← h3, ← hc _ (Finset.inter_subset_left.trans hD)]
      congr 1; ext a; simp⟩
  exact ⟨d, by simpa using hd, e, by simpa using he, l.map Subtype.val, stable_restrict P v W hl⟩

/-- Gluing at the last agent `v` of a good prefix. -/
theorem good_glue (P : Profile α) (w x v d e : α) (l : List α) (h2 : P.Good (v :: d :: e :: l))
    (h3 : ¬ P.Bad w x v d) (h4 : ¬ P.Bad x v d e) :
    ∀ A : List α, P.Good (A ++ [w, x, v]) → P.Good (A ++ [w, x, v] ++ d :: e :: l)
  | [], _ => ⟨h3, h4, h2⟩
  | [_], h => ⟨h.1, h3, h4, h2⟩
  | [_, b], h => ⟨h.1, good_glue P w x v d e l h2 h3 h4 [b] h.2⟩
  | [_, b, c], h => ⟨h.1, good_glue P w x v d e l h2 h3 h4 [b, c] h.2⟩
  | _ :: b :: c :: f :: A, h => ⟨h.1, good_glue P w x v d e l h2 h3 h4 (b :: c :: f :: A) h.2⟩

/-- Gluing after a prefix whose last agent `v` prefers `u` to everybody that follows. -/
theorem good_glue_close (P : Profile α) (u v : α) (l : List α) (h2 : P.Good (v :: l))
    (h3 : ∀ y ∈ l, P.Prefers v u y) :
    ∀ A : List α, P.Good (A ++ [u, v]) →
      (∀ y ∈ l, ∀ A' t, A = A' ++ [t] → ¬ P.Bad t u v y) → P.Good (A ++ u :: v :: l) := by
  have h0 : P.Good (u :: v :: l) := by
    rcases l with _ | ⟨y, _ | ⟨x, l⟩⟩
    · trivial
    · trivial
    · exact ⟨fun hb => Prefers.asymm (h3 x (by simp)) hb.1, h2⟩
  intro A
  induction A with
  | nil => intro _ _; exact h0
  | cons a A ih =>
    intro hg hb
    have ht : ∀ y ∈ l, ∀ A' t, A = A' ++ [t] → ¬ P.Bad t u v y := by
      intro y hy A' t hA
      exact hb y hy (a :: A') t (by simp [hA])
    rcases A with _ | ⟨b, _ | ⟨c, _ | ⟨f, A⟩⟩⟩
    · rcases l with _ | ⟨y, l⟩
      · trivial
      · exact ⟨hb y (by simp) [] a rfl, h0⟩
    · exact ⟨hg.1, ih trivial ht⟩
    · exact ⟨hg.1, ih hg.2 ht⟩
    · exact ⟨hg.1, ih hg.2 ht⟩

/-- Two lists that share exactly the agent `v` make an order of all agents. -/
theorem order_glue [Fintype α] [DecidableEq α] (A : List α) (v : α) (l : List α)
    (hA : (A ++ [v]).Nodup) (hl : (v :: l).Nodup)
    (hm : ∀ a, a ∈ v :: l ↔ a = v ∨ a ∈ Finset.univ \ (A ++ [v]).toFinset) :
    (A ++ v :: l).Nodup ∧ ∀ a, a ∈ A ++ v :: l := by
  have hvA : v ∉ A := by
    intro h
    exact (List.disjoint_of_nodup_append hA) h (by simp)
  constructor
  · refine List.Nodup.append (List.Nodup.of_append_left hA) hl ?_
    intro a ha hal
    rcases (hm a).1 hal with rfl | h
    · exact hvA ha
    · simp [ha] at h
  · intro a
    by_cases h : a ∈ A
    · simp [h]
    · refine List.mem_append_right _ ((hm a).2 ?_)
      by_cases hav : a = v
      · exact Or.inl hav
      · right; simp [h, hav]

theorem card_outside [Fintype α] [DecidableEq α] {L : List α} (h : L.Nodup) :
    (Finset.univ \ L.toFinset).card + L.length = Fintype.card α := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L.toFinset)
  rw [List.toFinset_card_of_nodup h] at h1
  simpa using h1

end basics

/-! ### Relations between the statements -/

theorem K_iff_U (m N : ℕ) : K m N ↔ U 0 0 m N := by
  constructor
  · intro h α _ _ hc P s D E hD hE ⟨h1, h2, h3⟩
    have hDE : D = E := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h1 h2
      exact Finset.Subset.antisymm h1 h2
    subst hDE
    exact h α hc P s D hD (by simpa using h3)
  · intro h α _ _ hc P s S hs hS
    exact h α hc P s S S hs hs ⟨by simp, by simp, by simpa using hS⟩

theorem K_mono {m m' N : ℕ} (h : K m N) (hm : m ≤ m') : K m' N := by
  intro α _ _ hc P s S hs hS
  obtain ⟨S', hS', hc'⟩ := Finset.exists_subset_card_eq (hS ▸ hm : m ≤ S.card)
  obtain ⟨c, h1, d, h2, l, h3⟩ := h α hc P s S' (fun h => hs (hS' h)) hc'
  exact ⟨c, hS' h1, d, hS' h2, l, h3⟩

/-- `K_N(N)` is `T(N+1)`. -/
theorem K_self_iff_T {N : ℕ} (hN : 2 ≤ N) : K N N ↔ T (N + 1) := by
  constructor
  · intro h α _ _ hc P r
    obtain ⟨c, -, d, -, l, hl⟩ := h α hc P r (Finset.univ.erase r) (by simp)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]; rfl)
    exact ⟨_, hl⟩
  · intro h α _ _ hc P s S hs hS
    have hall : ∀ a, a ≠ s → a ∈ S := by
      have : S = Finset.univ.erase s := by
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rintro rfl; exact hs ha
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc, hS]; simp
      intro a ha; rw [this]; simp [ha]
    obtain ⟨l, hl⟩ := h α hc P s
    have hlen : (s :: l).length = N + 1 := by
      rw [← hc, ← List.toFinset_card_of_nodup hl.1, ← Finset.card_univ]
      congr 1; ext a; simpa using hl.2.1 a
    rcases l with _ | ⟨c, _ | ⟨d, l⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · have hn := hl.1
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      exact ⟨c, hall c (Ne.symm hn.1.1), d, hall d (Ne.symm hn.1.2.1), l, hl⟩

/-! ### The step -/

section step
variable {α : Type} [Fintype α] [DecidableEq α]

/-- `D`: the unplaced agents `d` for which the window `(w,x,v,d)` is good. -/
def setD (P : Profile α) (A : List α) (w x v : α) : Finset α :=
  Finset.univ.filter fun d => d ∉ A ++ [w, x, v] ∧ ¬ P.Bad w x v d

/-- `E`: the unplaced agents `e` such that `v` prefers `x` to `e`. -/
def setE (P : Profile α) (A : List α) (w x v : α) : Finset α :=
  Finset.univ.filter fun e => e ∉ A ++ [w, x, v] ∧ P.Prefers v x e

/-- The step: a good prefix `A, w, x, v` whose sets `D`, `E` contain an unavoidable pattern
extends to a stable order of all agents. `M` is the number of unplaced agents. -/
theorem prefix_step {p q r M : ℕ} (hU : U p q r M) (P : Profile α) (A : List α) (w x v : α)
    (hnd : (A ++ [w, x, v]).Nodup) (hg : P.Good (A ++ [w, x, v]))
    (hc : Fintype.card α = (A ++ [w, x, v]).length + M)
    (D E : Finset α) (hD : D ⊆ setD P A w x v) (hE : E ⊆ setE P A w x v)
    (hs : Shape p q r D E) :
    ∃ d ∈ D, ∃ e ∈ E, ∃ l, P.Stable (A ++ [w, x, v] ++ d :: e :: l) := by
  have hW := card_outside hnd
  obtain ⟨d, hd, e, he, l, h1, h2, h3⟩ := U_on hU P v
    (Finset.univ \ (A ++ [w, x, v]).toFinset) (by simp) (by omega) D E
    (fun a ha => by have := hD ha; simp [setD] at this ⊢; tauto)
    (fun a ha => by have := hE ha; simp [setE] at this ⊢; tauto) hs
  refine ⟨d, hd, e, he, l, ?_⟩
  have hd' : ¬ P.Bad w x v d := by have := hD hd; simp only [setD, Finset.mem_filter] at this; tauto
  have he' : P.Prefers v x e := by have := hE he; simp only [setE, Finset.mem_filter] at this; tauto
  have hA : A ++ [w, x, v] = (A ++ [w, x]) ++ [v] := by simp
  have ho := order_glue (A ++ [w, x]) v (d :: e :: l) (hA ▸ hnd) h1 (hA ▸ h2)
  have hL : A ++ [w, x, v] ++ d :: e :: l = (A ++ [w, x]) ++ v :: d :: e :: l := by simp
  exact ⟨hL ▸ ho.1, hL ▸ ho.2, good_glue P w x v d e l h3 hd' (fun hb => Prefers.asymm he' hb.1) A hg⟩

omit [Fintype α] in
/-- When do `D, E` contain a pair of sets of shape `p.q.r`? -/
theorem contains_shape_iff (p q r : ℕ) (D E : Finset α) :
    (∃ D' ⊆ D, ∃ E' ⊆ E, Shape p q r D' E') ↔
      r ≤ (D ∩ E).card ∧ r + p ≤ D.card ∧ r + q ≤ E.card ∧ r + p + q ≤ (D ∪ E).card := by
  constructor
  · rintro ⟨D', hD, E', hE, h1, h2, h3⟩
    have a1 := Finset.card_le_card (Finset.inter_subset_inter hD hE)
    have a2 := Finset.card_le_card hD
    have a3 := Finset.card_le_card hE
    have a4 := Finset.card_le_card (Finset.union_subset_union hD hE)
    have b1 := Finset.card_sdiff_add_card_inter D' E'
    have b2 := Finset.card_sdiff_add_card_inter E' D'
    rw [Finset.inter_comm] at b2
    have b3 := Finset.card_union_add_card_inter D' E'
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    have b1 := Finset.card_sdiff_add_card_inter D E
    have b2 := Finset.card_sdiff_add_card_inter E D
    rw [Finset.inter_comm] at b2
    have b3 := Finset.card_union_add_card_inter D E
    obtain ⟨R, hR, cR⟩ := Finset.exists_subset_card_eq h1
    have cC : ((D ∩ E) \ R).card = (D ∩ E).card - r := by
      rw [Finset.card_sdiff_of_subset hR, cR]
    obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq
      (min_le_left (D \ E).card p)
    obtain ⟨Y, hY, cY⟩ := Finset.exists_subset_card_eq
      (min_le_left (E \ D).card q)
    obtain ⟨C1, hC1, cC1⟩ := Finset.exists_subset_card_eq
      (show p - min (D \ E).card p ≤ ((D ∩ E) \ R).card by omega)
    have cC' : (((D ∩ E) \ R) \ C1).card = (D ∩ E).card - r - (p - min (D \ E).card p) := by
      rw [Finset.card_sdiff_of_subset hC1, cC, cC1]
    obtain ⟨C2, hC2, cC2⟩ := Finset.exists_subset_card_eq
      (show q - min (E \ D).card q ≤ (((D ∩ E) \ R) \ C1).card by omega)
    have mR : ∀ a ∈ R, a ∈ D ∧ a ∈ E := fun a ha => by simpa using hR ha
    have mX : ∀ a ∈ X, a ∈ D ∧ a ∉ E := fun a ha => by simpa using hX ha
    have mY : ∀ a ∈ Y, a ∈ E ∧ a ∉ D := fun a ha => by simpa using hY ha
    have m1 : ∀ a ∈ C1, (a ∈ D ∧ a ∈ E) ∧ a ∉ R := fun a ha => by simpa using hC1 ha
    have m2 : ∀ a ∈ C2, ((a ∈ D ∧ a ∈ E) ∧ a ∉ R) ∧ a ∉ C1 := fun a ha => by simpa using hC2 ha
    refine ⟨R ∪ (X ∪ C1), ?_, R ∪ (Y ∪ C2), ?_, ?_, ?_, ?_⟩
    · intro a ha; grind
    · intro a ha; grind
    · have : (R ∪ (X ∪ C1)) \ (R ∪ (Y ∪ C2)) = X ∪ C1 := by ext a; grind
      rw [this, Finset.card_union_of_disjoint, cX, cC1]
      · omega
      · rw [Finset.disjoint_left]; grind
    · have : (R ∪ (Y ∪ C2)) \ (R ∪ (X ∪ C1)) = Y ∪ C2 := by ext a; grind
      rw [this, Finset.card_union_of_disjoint, cY, cC2]
      · omega
      · rw [Finset.disjoint_left]; grind
    · have : (R ∪ (X ∪ C1)) ∩ (R ∪ (Y ∪ C2)) = R := by ext a; grind
      rw [this, cR]

/-- The step with `p = q = 0`: `D ∩ E` has at least `t` members and `K_t` holds for the
number of unplaced agents. -/
theorem prefix_step_K {t M : ℕ} (hK : K t M) (P : Profile α) (A : List α) (w x v : α)
    (hnd : (A ++ [w, x, v]).Nodup) (hg : P.Good (A ++ [w, x, v]))
    (hc : Fintype.card α = (A ++ [w, x, v]).length + M)
    (ht : t ≤ (setD P A w x v ∩ setE P A w x v).card) :
    ∃ l, P.Stable (A ++ [w, x, v] ++ l) := by
  obtain ⟨S, hS, cS⟩ := Finset.exists_subset_card_eq ht
  obtain ⟨d, -, e, -, l, hl⟩ := prefix_step ((K_iff_U t M).1 hK) P A w x v hnd hg hc S S
    (hS.trans Finset.inter_subset_left) (hS.trans Finset.inter_subset_right)
    ⟨by simp, by simp, by simpa using cS⟩
  exact ⟨_, hl⟩

/-- The same, with a set `G` of agents that may follow in either place. -/
theorem prefix_step_set {t M : ℕ} (hK : K t M) (P : Profile α) (A : List α) (w x v : α)
    (hnd : (A ++ [w, x, v]).Nodup) (hg : P.Good (A ++ [w, x, v]))
    (hc : Fintype.card α = (A ++ [w, x, v]).length + M) (G : Finset α) (ht : t ≤ G.card)
    (hG : ∀ y ∈ G, y ∉ A ++ [w, x, v] ∧ ¬ P.Bad w x v y ∧ P.Prefers v x y) :
    ∃ l, P.Stable (A ++ [w, x, v] ++ l) := by
  refine prefix_step_K hK P A w x v hnd hg hc (ht.trans (Finset.card_le_card ?_))
  intro y hy
  have := hG y hy
  simp only [setD, setE, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

end step

/-! ### Starts from `K_t` two or three agents earlier -/

theorem K_of_K_sub_two {t m N : ℕ} (h : K t (N - 2)) (h1 : 2 * t + 2 ≤ m) (h2 : m ≤ N) :
    K m N := by
  intro α _ _ hc P s S hs hS
  by_contra hno
  have key : ∀ c ∈ S, ∀ b ∈ S, b ≠ c → (∀ y ∈ S, y ≠ c → y ≠ b → P.Prefers c b y) →
      m < (S.filter fun y => y ≠ b ∧ y ≠ c ∧ P.Prefers b y s ∧ P.Prefers c s y).card + t + 2 := by
    intro c hcS b hbS hbc hf
    by_contra hlt
    set B := S.filter fun y => y ≠ b ∧ y ≠ c ∧ P.Prefers b y s ∧ P.Prefers c s y with hB
    set G := (S \ {b, c}) \ B with hG
    have c1 : (S \ {b, c}).card = m - 2 := by
      rw [Finset.card_sdiff_of_subset, Finset.card_pair hbc, hS]
      intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
    have c2 : _ ≤ G.card := Finset.le_card_sdiff B (S \ {b, c})
    obtain ⟨l, hl⟩ := prefix_step_set h P [] s b c
      (by
        have : s ≠ b := fun e => hs (e ▸ hbS)
        have : s ≠ c := fun e => hs (e ▸ hcS)
        simp [*]) trivial (by simp; omega) G (by omega)
      (by
        intro y hy
        simp only [hG, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy
        obtain ⟨⟨hyS, hyb, hyc⟩, hy2⟩ := hy
        refine ⟨?_, fun hb => hy2 ⟨hyS, hyb, hyc, hb.1, hb.2⟩, hf y hyS hyc hyb⟩
        have : y ≠ s := fun e => hs (e ▸ hyS)
        simp [*])
    exact hno ⟨b, hbS, c, hcS, l, hl⟩
  have fav : ∀ c ∈ S, ∃ b ∈ S, b ≠ c ∧ ∀ y ∈ S, y ≠ c → y ≠ b → P.Prefers c b y := by
    intro c hcS
    have hne : (S.erase c).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hcS]; omega
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (S.erase c) (P.rank c) hne
    rw [Finset.mem_erase] at hb
    refine ⟨b, hb.2, hb.1, fun y hy hyc hyb => ?_⟩
    exact lt_of_le_of_ne (hmin y (Finset.mem_erase.2 ⟨hyc, hy⟩)) (fun e => hyb (P.inj c e).symm)
  have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨c, hcS⟩ := hne
  obtain ⟨b, hbS, hbc, hfb⟩ := fav c hcS
  obtain ⟨a, haS, hab, hfa⟩ := fav b hbS
  have k1 := key c hcS b hbS hbc hfb
  have k2 := key b hbS a haS hab hfa
  have hdis : Disjoint (S.filter fun y => y ≠ b ∧ y ≠ c ∧ P.Prefers b y s ∧ P.Prefers c s y)
      (S.filter fun y => y ≠ a ∧ y ≠ b ∧ P.Prefers a y s ∧ P.Prefers b s y) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    exact Prefers.asymm hy.2.2.2.1 hy'.2.2.2.2
  have hsub : (S.filter fun y => y ≠ b ∧ y ≠ c ∧ P.Prefers b y s ∧ P.Prefers c s y) ∪
      (S.filter fun y => y ≠ a ∧ y ≠ b ∧ P.Prefers a y s ∧ P.Prefers b s y) ⊆ S.erase b := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hy ⊢
    tauto
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hbS] at hle
  omega

/-- In a finite set with more than `k` members some member has exactly `k` members before it. -/
theorem exists_with_count {α : Type} [DecidableEq α] (f : α → ℕ) (hf : Function.Injective f)
    (S : Finset α) : ∀ k, k < S.card → ∃ x ∈ S, (S.filter fun y => f y < f x).card = k := by
  intro k
  induction k with
  | zero =>
    intro h
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S f (Finset.card_pos.1 h)
    refine ⟨x, hx, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy => not_lt.2 (hmin y hy)
  | succ k ih =>
    intro h
    obtain ⟨x, hx, hk⟩ := ih (by omega)
    have hne : (S.filter fun y => f x < f y).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at he
      have : S ⊆ insert x (S.filter fun y => f y < f x) := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases e : y = x
        · exact Or.inl e
        · exact Or.inr ⟨hy, lt_of_le_of_ne (not_lt.1 (he hy)) (fun h => e (hf h))⟩
      have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
      omega
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ f hne
    rw [Finset.mem_filter] at hz
    refine ⟨z, hz.1, ?_⟩
    have : (S.filter fun y => f y < f z) = insert x (S.filter fun y => f y < f x) := by
      ext y
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : y = x
        · exact Or.inl e
        · refine Or.inr ⟨h1, ?_⟩
          by_contra h3
          have h4 : f x < f y := lt_of_le_of_ne (not_lt.1 h3) (fun h => e (hf h).symm)
          exact absurd (hmin y (Finset.mem_filter.2 ⟨h1, h4⟩)) (not_le.2 h2)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hx, hz.2⟩
        · exact ⟨h1, h2.trans hz.2⟩
    rw [this, Finset.card_insert_of_notMem (by simp), hk]

/-- The common part of the two statements below: `c` outside `S`. -/
theorem start_of_K_sub_three {t N : ℕ} (h : K t (N - 3)) {α : Type} [Fintype α] [DecidableEq α]
    (hc : Fintype.card α = N + 1) (P : Profile α) (s c : α) (S : Finset α) (hs : s ∉ S)
    (hcS : c ∉ S) (hsc : s ≠ c) (hS : 2 * t + 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ l, P.Stable (s :: x :: y :: l) := by
  have hN : 2 * t + 3 + 2 ≤ N + 1 := by
    have h1 : (insert s (insert c S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hsc, hs]), Finset.card_insert_of_notMem hcS]
    have h2 := Finset.card_le_univ (insert s (insert c S))
    omega
  have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image S (P.rank c) hne
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image S (P.rank c) hne
  obtain ⟨x, hx, hk⟩ := exists_with_count (P.rank c) (P.inj c) S (t + 1) (by omega)
  -- the members after `x`
  have hafter : t + 1 ≤ (S.filter fun y => P.rank c x < P.rank c y).card := by
    have : S ⊆ insert x ((S.filter fun y => P.rank c y < P.rank c x) ∪
        (S.filter fun y => P.rank c x < P.rank c y)) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      by_cases e : y = x
      · exact Or.inl e
      · rcases lt_or_gt_of_ne (fun h => e (P.inj c h)) with h | h
        · exact Or.inr (Or.inl ⟨hy, h⟩)
        · exact Or.inr (Or.inr ⟨hy, h⟩)
    have h1 := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_union_le (S.filter fun y => P.rank c y < P.rank c x)
      (S.filter fun y => P.rank c x < P.rank c y)
    omega
  have hstep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ P.Bad s a b c → ∀ G : Finset α, G ⊆ S → t ≤ G.card →
      (∀ y ∈ G, P.Prefers c b y ∧ P.Prefers c y a) →
      ∃ x ∈ S, ∃ y ∈ S, ∃ l, P.Stable (s :: x :: y :: l) := by
    intro a ha b hb hab hg G hGS ht hG
    obtain ⟨l, hl⟩ := prefix_step_set h P [s] a b c
      (by
        have h1 : s ≠ a := fun e => hs (e ▸ ha)
        have h2 : s ≠ b := fun e => hs (e ▸ hb)
        have h3 : a ≠ c := fun e => hcS (e ▸ ha)
        have h4 : b ≠ c := fun e => hcS (e ▸ hb)
        simp [*]) ⟨hg, trivial⟩ (by simp; omega) G ht
      (by
        intro y hy
        obtain ⟨h1, h2⟩ := hG y hy
        refine ⟨?_, fun hbad => Prefers.asymm h2 hbad.2, h1⟩
        have h3 : y ≠ s := fun e => hs (e ▸ hGS hy)
        have h4 : y ≠ c := fun e => hcS (e ▸ hGS hy)
        have h5 : y ≠ a := fun e => lt_irrefl _ (e ▸ h2 : P.Prefers c a a)
        have h6 : y ≠ b := fun e => lt_irrefl _ (e ▸ h1 : P.Prefers c b b)
        simp [*])
    exact ⟨a, ha, b, hb, _, hl⟩
  have hqx : q ≠ x := by
    rintro rfl
    have : (S.filter fun y => P.rank c q < P.rank c y) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 (hqmax y hy)
    rw [this] at hafter; simp at hafter
  have hpx : x ≠ p := by
    rintro rfl
    have : (S.filter fun y => P.rank c y < P.rank c x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 (hpmin y hy)
    rw [this] at hk; simp at hk
  by_cases h1 : P.Bad s q x c
  · by_cases h2 : P.Bad s x p c
    · exact absurd h2.1 (Prefers.asymm h1.2)
    · refine hstep x hx p hp hpx h2 ((S.filter fun y => P.rank c y < P.rank c x).erase p)
        ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ?_ ?_
      · have := Finset.pred_card_le_card_erase
          (s := S.filter fun y => P.rank c y < P.rank c x) (a := p)
        omega
      · intro y hy
        rw [Finset.mem_erase, Finset.mem_filter] at hy
        exact ⟨lt_of_le_of_ne (hpmin y hy.2.1) (fun e => hy.1 (P.inj c e).symm), hy.2.2⟩
  · refine hstep q hq x hx hqx h1 ((S.filter fun y => P.rank c x < P.rank c y).erase q)
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ?_ ?_
    · have := Finset.pred_card_le_card_erase
        (s := S.filter fun y => P.rank c x < P.rank c y) (a := q)
      omega
    · intro y hy
      rw [Finset.mem_erase, Finset.mem_filter] at hy
      exact ⟨hy.2.2, lt_of_le_of_ne (hqmax y hy.2.1) (fun e => hy.1 (P.inj c e))⟩

theorem T_of_K_sub_three {t N : ℕ} (h : K t (N - 3)) (hN : 2 * t + 4 ≤ N) : T (N + 1) := by
  intro α _ _ hc P s
  have h1 : (Finset.univ.erase s : Finset α).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]; rfl
  obtain ⟨c, hcs⟩ : (Finset.univ.erase s : Finset α).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨x, -, y, -, l, hl⟩ := start_of_K_sub_three h hc P s c ((Finset.univ.erase s).erase c)
    (by simp) (by simp) (Finset.ne_of_mem_erase hcs).symm
    (by rw [Finset.card_erase_of_mem hcs, h1]; omega)
  exact ⟨_, hl⟩

theorem K_of_K_sub_three {t m N : ℕ} (h : K t (N - 3)) (hm : 2 * t + 3 ≤ m) (hN : m < N) :
    K m N := by
  intro α _ _ hc P s S hs hS
  obtain ⟨c, hcu⟩ : (Finset.univ \ insert s S : Finset α).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_insert_of_notMem hs, Finset.card_univ]
    omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hcu
  exact start_of_K_sub_three h hc P s c S hs hcu.2 (Ne.symm hcu.1) (by omega)

/-! ### Closing prefixes -/

section closing
variable {α : Type} [Fintype α] [DecidableEq α]

/-- `A, u, v` is a closing prefix: distinct agents, not all of them, no bad window inside, the
window that ends with an outside agent `y` is good for every `y`, and `v` prefers `u` to every
outside agent. -/
def ClosingPrefix (P : Profile α) (A : List α) (u v : α) : Prop :=
  (A ++ [u, v]).Nodup ∧ (∃ y, y ∉ A ++ [u, v]) ∧ P.Good (A ++ [u, v]) ∧
    (∀ y, y ∉ A ++ [u, v] → ∀ A' t, A = A' ++ [t] → ¬ P.Bad t u v y) ∧
    ∀ y, y ∉ A ++ [u, v] → P.Prefers v u y

theorem closing_prefix_extends (P : Profile α) (A : List α) (u v : α)
    (h : ClosingPrefix P A u v)
    (hT : T (Fintype.card α - (A ++ [u, v]).length + 1)) :
    ∃ l, P.Stable (A ++ [u, v] ++ l) := by
  obtain ⟨h1, -, h2, h3, h4⟩ := h
  have hW := card_outside h1
  obtain ⟨l, k1, k2, k3⟩ := T_on hT P v (Finset.univ \ (A ++ [u, v]).toFinset) (by simp) (by omega)
  have hA : A ++ [u, v] = (A ++ [u]) ++ [v] := by simp
  have hL : A ++ [u, v] ++ l = (A ++ [u]) ++ v :: l := by simp
  have ho := order_glue (A ++ [u]) v l (hA ▸ h1) k1 (hA ▸ k2)
  have hout : ∀ y ∈ l, y ∉ A ++ [u, v] := by
    intro y hy
    have hyv : y ≠ v := by
      rintro rfl; exact (List.nodup_cons.1 k1).1 hy
    rcases (k2 y).1 (List.mem_cons_of_mem _ hy) with e | e
    · exact absurd e hyv
    · simp at e ⊢; tauto
  refine ⟨l, hL ▸ ho.1, hL ▸ ho.2, ?_⟩
  have := good_glue_close P u v l k3 (fun y hy => h4 y (hout y hy)) A h2
    (fun y hy => h3 y (hout y hy))
  simpa using this

end closing

/-- Every agent has a favourite in a set that contains somebody else. -/
theorem exists_fav {α : Type} (P : Profile α) (c : α) (S : Finset α) (h : S.Nonempty) :
    ∃ b ∈ S, ∀ y ∈ S, y ≠ b → P.Prefers c b y := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image S (P.rank c) h
  exact ⟨b, hb, fun y hy hyb => lt_of_le_of_ne (hmin y hy) (fun e => hyb (P.inj c e).symm)⟩

theorem P_of_T_sub_two {n : ℕ} (hn : 4 ≤ n) (h : T (n - 2)) : Ex n := by
  intro α _ _ hc P
  have hcard : ∀ X : Finset α, X.card < n → (Finset.univ \ X).Nonempty := by
    intro X hX
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨c, -⟩ := hcard ∅ (by simp; omega)
  obtain ⟨b, hb, hfb⟩ := exists_fav P c (Finset.univ \ {c}) (hcard _ (by simp; omega))
  obtain ⟨a, ha, hfa⟩ := exists_fav P b (Finset.univ \ {b, c})
    (hcard _ (Finset.card_le_two.trans_lt (by omega)))
  obtain ⟨z, hz⟩ := hcard {a, b, c} (Finset.card_le_three.trans_lt (by omega))
  simp at hb ha hz
  obtain ⟨l, hl⟩ := closing_prefix_extends P [a] b c
    ⟨by simp; tauto, ⟨z, by simpa using hz⟩, trivial, by
      intro y hy A' t ht
      have : t = a := by
        rcases A' with _ | ⟨_, _ | _⟩ <;> simp at ht
        exact ht.symm
      subst this
      simp at hy
      exact fun hbad => Prefers.asymm (hfa y (by simp; tauto) hy.1) hbad.1, by
      intro y hy
      simp at hy
      exact hfb y (by simp; tauto) hy.2.1⟩
    (by simpa [hc, show n - 3 + 1 = n - 2 by omega] using h)
  exact ⟨_, hl⟩

theorem P_of_T_sub_three {n : ℕ} (hn : 5 ≤ n) (h3 : ¬ 3 ∣ n) (h : T (n - 3)) : Ex n := by
  intro α _ _ hc P
  by_contra hno
  have hcard : ∀ X : Finset α, X.card < n → (Finset.univ \ X).Nonempty := by
    intro X hX
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hfav : ∀ d : α, ∃ c, c ≠ d ∧ ∀ y, y ≠ d → y ≠ c → P.Prefers d c y := by
    intro d
    obtain ⟨b, hb, hfb⟩ := exists_fav P d (Finset.univ \ {d}) (hcard _ (by simp; omega))
    exact ⟨b, by simpa using hb, fun y hy hyb => hfb y (by simpa using hy) hyb⟩
  choose g hg1 hg2 using hfav
  -- the favourite `c` of `d` ranks `d` last, and the favourite of `c` prefers `d` to the others
  have key : ∀ d, (∀ a, a ≠ d → a ≠ g d → P.Prefers (g d) a d) ∧
      g (g d) ≠ d ∧ ∀ a, a ≠ g (g d) → a ≠ g d → a ≠ d → P.Prefers (g (g d)) d a := by
    intro d
    set c := g d with hcdef
    have hcd : c ≠ d := hg1 d
    obtain ⟨b, hb, hfb⟩ := exists_fav P c (Finset.univ \ {c, d})
      (hcard _ (Finset.card_le_two.trans_lt (by omega)))
    simp at hb
    have hbad : ∀ a, a ≠ b → a ≠ c → a ≠ d → P.Bad a b c d := by
      intro a hab hac had
      by_contra hgood
      obtain ⟨z, hz⟩ := hcard {a, b, c, d} (Finset.card_le_four.trans_lt (by omega))
      simp at hz
      obtain ⟨l, hl⟩ := closing_prefix_extends P [a, b] c d
        ⟨by simp; tauto, ⟨z, by simpa using hz⟩, ⟨hgood, trivial⟩, by
          intro y hy A' t ht
          have : t = b := by
            rcases A' with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at ht
            exact ht.2.symm
          subst this
          simp at hy
          exact fun hbad => Prefers.asymm (hfb y (by simp; tauto) hy.2.1) hbad.1, by
          intro y hy
          simp at hy
          exact hg2 d y hy.2.2.2 hy.2.2.1⟩
        (by simpa [hc, show n - 4 + 1 = n - 3 by omega] using h)
      exact hno ⟨_, hl⟩
    obtain ⟨a, ha⟩ := hcard {b, c, d} (Finset.card_le_three.trans_lt (by omega))
    simp at ha
    have hbd : P.Prefers c b d :=
      (hfb a (by simp; tauto) ha.1).trans (hbad a ha.1 ha.2.1 ha.2.2).2
    have hgc : g c ≠ d := by
      intro e
      exact Prefers.asymm hbd (e ▸ hg2 c b hb.1 (by rw [e]; exact hb.2))
    have hgcb : g c = b := by
      by_contra e
      exact Prefers.asymm (hfb (g c) (by simp; exact ⟨hg1 c, hgc⟩) e) (hg2 c b hb.1 (Ne.symm e))
    refine ⟨fun a had hac => ?_, hgc, fun a h1 h2 h3 => ?_⟩
    · by_cases hab : a = b
      · exact hab ▸ hbd
      · exact (hbad a hab hac had).2
    · rw [hgcb] at h1 ⊢
      exact (hbad a h1 h2 h3).1
  have hcube : ∀ d, g (g (g d)) = d := by
    intro d
    obtain ⟨-, k1, k2⟩ := key d
    obtain ⟨m1, -, -⟩ := key (g d)
    by_contra e
    have hbd : d ≠ g (g d) := Ne.symm k1
    have h1 := hg2 (g (g d)) d hbd (Ne.symm e)
    by_cases e2 : g (g (g d)) = g d
    · rw [e2] at h1
      exact Prefers.asymm h1 (m1 d (Ne.symm (hg1 d)) hbd)
    · exact Prefers.asymm h1 (k2 _ (hg1 _) e2 e)
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := α) (p := 3) (n := 1) (f := g)
    (by funext d; exact hcube d)
  have hfix : Fintype.card (Function.fixedPoints g) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨d, hd⟩ => hg1 d hd⟩
  rw [hfix, hc] at hmod
  exact h3 ((Nat.modEq_zero_iff_dvd).1 hmod)

/-! ### Four and five agents -/

theorem T_small {n : ℕ} (hn : n ≤ 3) : T n := by
  intro α _ _ hc P r
  have hlen : (Finset.univ.erase r : Finset α).toList.length = n - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]
  refine ⟨(Finset.univ.erase r).toList, ?_, ?_, ?_⟩
  · simp [Finset.nodup_toList]
  · intro a; simp; tauto
  · rcases h : (Finset.univ.erase r : Finset α).toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · trivial
    · trivial
    · trivial
    · rw [h] at hlen; simp at hlen; omega

theorem T_four : T 4 := by
  intro α _ _ hc P r
  have h1 : (Finset.univ.erase r : Finset α).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := Finset.card_eq_three.1 h1
  have hm : ∀ a, a ≠ r → a = x ∨ a = y ∨ a = z := by
    intro a ha
    have : a ∈ (Finset.univ.erase r : Finset α) := by simp [ha]
    rw [he] at this; simpa using this
  have hr : ∀ a, a ∈ (Finset.univ.erase r : Finset α) → r ≠ a := by
    intro a ha; exact (Finset.ne_of_mem_erase ha).symm
  rw [he] at hr
  have hx := hr x (by simp); have hy := hr y (by simp); have hz := hr z (by simp)
  by_cases hb : P.Bad r x y z
  · refine ⟨[y, x, z], ?_, ?_, fun hb' => Prefers.asymm hb.1 hb'.2, trivial⟩
    · simp; tauto
    · intro a; have := hm a; simp; tauto
  · refine ⟨[x, y, z], ?_, ?_, hb, trivial⟩
    · simp; tauto
    · intro a; have := hm a; simp; tauto

set_option maxHeartbeats 2000000 in
theorem T_five : T 5 := by
  intro α _ _ hc P r
  by_contra hno
  have hcard : ∀ X : Finset α, X.card < 5 → (Finset.univ \ X).Nonempty := by
    intro X hX
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hfav : ∀ c, ∃ b, c ≠ r → b ≠ r ∧ b ≠ c ∧ ∀ y, y ≠ r → y ≠ c → y ≠ b → P.Prefers c b y := by
    intro c
    obtain ⟨b, hb, hfb⟩ := exists_fav P c (Finset.univ \ {r, c})
      (hcard _ (Finset.card_le_two.trans_lt (by omega)))
    simp at hb
    exact ⟨b, fun _ => ⟨hb.1, hb.2, fun y h1 h2 h3 => hfb y (by simp; tauto) h3⟩⟩
  choose f hf using hfav
  have f1 : ∀ c, c ≠ r → f c ≠ r := fun c h => (hf c h).1
  have f2 : ∀ c, c ≠ r → f c ≠ c := fun c h => (hf c h).2.1
  have f3 : ∀ c, c ≠ r → ∀ y, y ≠ r → y ≠ c → y ≠ f c → P.Prefers c (f c) y :=
    fun c h => (hf c h).2.2
  -- nobody has `r` on top
  have hA : ∀ q, q ≠ r → P.Prefers q (f q) r := by
    intro q hq
    by_contra hcon
    have h0 : P.Prefers q r (f q) := (prefers_or P q (f1 q hq)).resolve_left hcon
    obtain ⟨z, hz⟩ := hcard {r, q} (Finset.card_le_two.trans_lt (by omega))
    simp at hz
    obtain ⟨l, hl⟩ := closing_prefix_extends P [] r q
      ⟨by simp; exact Ne.symm hq, ⟨z, by simpa using hz⟩, trivial, by
        intro y _ A' t ht; simp at ht, by
        intro y hy
        simp at hy
        by_cases e : y = f q
        · exact e ▸ h0
        · exact h0.trans (f3 q hq y hy.1 hy.2 e)⟩
      (by simpa [hc] using T_four)
    exact hno ⟨_, hl⟩
  -- a prefix `r, a, b, c` in which `a` is a favourite of `b` and `b` of `c`
  have hclose : ∀ a b c, a ≠ r → b ≠ r → c ≠ r → a ≠ b → a ≠ c → b = f c →
      (∀ y, y ≠ r → y ≠ a → y ≠ b → y ≠ c → P.Prefers b a y) → P.Bad r a b c := by
    intro a b c ha hb hc' hab hac hbc hba
    have hbc' : b ≠ c := by rw [hbc]; exact f2 c hc'
    by_contra hgood
    obtain ⟨z, hz⟩ := hcard {r, a, b, c} (Finset.card_le_four.trans_lt (by omega))
    simp at hz
    obtain ⟨l, hl⟩ := closing_prefix_extends P [r, a] b c
      ⟨by simp; tauto, ⟨z, by simpa using hz⟩, ⟨hgood, trivial⟩, by
        intro y hy A' t ht
        have : t = a := by
          rcases A' with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at ht
          exact ht.2.symm
        subst this
        simp at hy
        exact fun hbad => Prefers.asymm (hba y (by tauto) (by tauto) (by tauto) (by tauto)) hbad.1,
        by
        intro y hy
        simp at hy
        rw [hbc]
        exact f3 c hc' y (by tauto) (by tauto) (by rw [← hbc]; tauto)⟩
      (by simpa [hc] using T_small (n := 2) (by omega))
    exact hno ⟨_, hl⟩
  -- no two agents are favourites of each other
  have hB : ∀ c, c ≠ r → f (f c) ≠ c := by
    intro c hc' e
    obtain ⟨a, ha, hfa⟩ := exists_fav P (f c) (Finset.univ \ {r, c, f c})
      (hcard _ (Finset.card_le_three.trans_lt (by omega)))
    simp at ha
    have hbad := hclose a (f c) c ha.1 (f1 c hc') hc' ha.2.2 ha.2.1 rfl
      (fun y h1 h2 h3 h4 => hfa y (by simp; tauto) h2)
    have := hA (f c) (f1 c hc')
    rw [e] at this
    exact Prefers.asymm this hbad.2
  have hC : ∀ c, c ≠ r → P.Prefers (f (f c)) c r ∧ P.Prefers (f c) r c := by
    intro c hc'
    exact hclose (f (f c)) (f c) c (f1 _ (f1 c hc')) (f1 c hc') hc' (f2 _ (f1 c hc')) (hB c hc') rfl
      (fun y h1 h2 h3 h4 => f3 (f c) (f1 c hc') y h1 h3 h2)
  have hall : ∀ a b c d : α, [r, a, b, c, d].Nodup → ∀ y, y ∈ [r, a, b, c, d] := by
    intro a b c d hn y
    have : [r, a, b, c, d].toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hn, hc]; rfl
    have h := Finset.mem_univ y
    rw [← this] at h
    simpa using h
  -- a cycle of length four
  have four : ∀ a, a ≠ r → [r, a, f a, f (f a), f (f (f a))].Nodup → f (f (f (f a))) = a → False := by
    intro a ha hn e
    have b1 := f1 a ha
    have b2 := f1 _ b1
    have b3 := f1 _ b2
    have hn' : [r, a, f (f a), f (f (f a)), f a].Nodup := by
      simp at hn ⊢; tauto
    refine hno ⟨_, hn', hall _ _ _ _ hn', ?_, ?_, trivial⟩
    · intro hbad
      have := (hC _ b3).2
      rw [e] at this
      exact Prefers.asymm this hbad.1
    · intro hbad
      exact Prefers.asymm ((hC a ha).1.trans (hC _ b1).2) hbad.1
  -- a cycle of length three and an agent whose favourite lies on it
  have three : ∀ a z, a ≠ r → z ≠ r → f z = a → [r, a, z, f (f a), f a].Nodup →
      f (f (f a)) = a → False := by
    intro a z ha hz hza hn e
    have b1 := f1 a ha
    have b2 := f1 _ b1
    refine hno ⟨_, hn, hall _ _ _ _ hn, ?_, ?_, trivial⟩
    · intro hbad
      have := (hC _ b2).2
      rw [e] at this
      exact Prefers.asymm this hbad.1
    · intro hbad
      have := f3 z hz (f a) b1 (by simp at hn; tauto) (by rw [hza]; exact f2 a ha)
      rw [hza] at this
      exact Prefers.asymm this hbad.1
  obtain ⟨a, ha⟩ := hcard {r} (by simp)
  simp at ha
  have b1 := f1 a ha
  have b2 := f1 _ b1
  have b3 := f1 _ b2
  have b4 := f1 _ b3
  have c1 := f2 a ha
  have c2 := f2 _ b1
  have c3 := f2 _ b2
  have c4 := f2 _ b3
  have d1 := hB a ha
  have d2 := hB _ b1
  have d3 := hB _ b2
  by_cases e : f (f (f a)) = a
  · -- the fourth agent
    obtain ⟨z, hz⟩ := hcard {r, a, f a, f (f a)} (Finset.card_le_four.trans_lt (by omega))
    simp at hz
    obtain ⟨z0, z1, z2, z3⟩ := hz
    have hn : [r, a, f a, f (f a), z].Nodup := by simp; grind
    have hzz := hall _ _ _ _ hn (f z)
    have g1 := f1 z z0
    have g2 := f2 z z0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzz
    rcases hzz with h | h | h | h | h
    · exact g1 h
    · exact three a z ha z0 h (by simp; grind) e
    · exact three (f a) z b1 z0 h (by rw [e]; simp; grind) (by rw [e])
    · exact three (f (f a)) z b2 z0 h (by rw [e]; simp; grind) (by rw [e])
    · exact g2 h
  · have hn : [r, a, f a, f (f a), f (f (f a))].Nodup := by simp; grind
    have hzz := hall _ _ _ _ hn (f (f (f (f a))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzz
    rcases hzz with h | h | h | h | h
    · exact b4 h
    · exact four a ha hn h
    · exact three (f a) a b1 ha rfl (by simp; grind) h
    · exact d3 h
    · exact c4 h

/-! ### The step for five -/

theorem K5_step {N : ℕ} (hN : 96 ≤ N) (h2 : K 5 (N - 2)) (h4 : K 5 (N - 4)) : K 5 N := by
  intro α _ _ hc P s S hs hS
  -- the agents outside
  set Y : Finset α := Finset.univ \ insert s S with hY
  have cY : Y.card = N - 5 := by
    rw [hY, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hs,
      Finset.card_univ]
    omega
  have mY : ∀ y ∈ Y, y ≠ s ∧ y ∉ S := by
    intro y hy; simpa [hY] using hy
  -- three members of `S` that agree on `{s,y}`
  have htrip : ∀ y ∈ Y, ∃ X ∈ S.powersetCard 3,
      (∀ b ∈ X, P.Prefers b y s) ∨ (∀ b ∈ X, P.Prefers b s y) := by
    intro y hy
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun b => P.Prefers b y s)
    rcases Nat.lt_or_ge (S.filter fun b => P.Prefers b y s).card 3 with hlt | hge
    · obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq
        (show 3 ≤ (S.filter fun b => ¬ P.Prefers b y s).card by omega)
      refine ⟨X, Finset.mem_powersetCard.2 ⟨hX.trans (Finset.filter_subset _ _), cX⟩, Or.inr ?_⟩
      intro b hb
      exact (prefers_or P b (mY y hy).1).resolve_left (Finset.mem_filter.1 (hX hb)).2
    · obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq hge
      refine ⟨X, Finset.mem_powersetCard.2 ⟨hX.trans (Finset.filter_subset _ _), cX⟩, Or.inl ?_⟩
      intro b hb
      exact (Finset.mem_filter.1 (hX hb)).2
  choose! g hg1 hg2 using htrip
  obtain ⟨X, hX, hcX⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := 9) (f := g) (t := S.powersetCard 3) hg1 (by rw [Finset.card_powersetCard, hS, cY]; simp [Nat.choose]; omega)
  set Y1 := Y.filter fun y => g y = X with hY1
  have mY1 : ∀ y ∈ Y1, y ∈ Y ∧
      ((∀ b ∈ X, P.Prefers b y s) ∨ (∀ b ∈ X, P.Prefers b s y)) := by
    intro y hy
    obtain ⟨h, e⟩ := Finset.mem_filter.1 hy
    have := hg2 y h
    rw [e] at this
    exact ⟨h, this⟩
  rw [Finset.mem_powersetCard] at hX
  obtain ⟨b1, b2, b3, h12, h13, h23, hpref, hsub⟩ : ∃ b1 b2 b3, b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      P.Prefers b2 b1 b3 ∧ ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → b ∈ X := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hX.2
    rcases prefers_or P y hxz with h | h
    · exact ⟨x, y, z, hxy, hxz, hyz, h, by simp⟩
    · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, h, by simp⟩
  have x1 := hsub b1 (by simp); have x2 := hsub b2 (by simp); have x3 := hsub b3 (by simp)
  have s1 := hX.1 x1; have s2 := hX.1 x2; have s3 := hX.1 x3
  have n1 : s ≠ b1 := fun e => hs (e ▸ s1)
  have n2 : s ≠ b2 := fun e => hs (e ▸ s2)
  have n3 : s ≠ b3 := fun e => hs (e ▸ s3)
  -- agreement on `{s,y}` makes the window `(s,b,b',y)` good
  have agree : ∀ y ∈ Y1, ∀ b ∈ X, ∀ b' ∈ X, ¬ P.Bad s b b' y := by
    intro y hy b hb b' hb' hbad
    rcases (mY1 y hy).2 with h | h
    · exact Prefers.asymm hbad.2 (h b' hb')
    · exact Prefers.asymm hbad.1 (h b hb)
  have ne : ∀ y ∈ Y1, y ≠ s ∧ y ≠ b1 ∧ y ≠ b2 ∧ y ≠ b3 := by
    intro y hy
    obtain ⟨h1, h2⟩ := mY y (mY1 y hy).1
    exact ⟨h1, fun e => h2 (e ▸ s1), fun e => h2 (e ▸ s2), fun e => h2 (e ▸ s3)⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Y1) (fun y => P.Prefers b3 b2 y)
  rcases Nat.lt_or_ge (Y1.filter fun y => P.Prefers b3 b2 y).card 5 with hlt | hge
  · -- at least six agents that `b3` prefers to `b2`
    set A := Y1.filter fun y => ¬ P.Prefers b3 b2 y with hA
    have cA : 6 ≤ A.card := by omega
    have mA : ∀ y ∈ A, y ∈ Y1 ∧ P.Prefers b3 y b2 := by
      intro y hy
      obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
      exact ⟨h, (prefers_or P b3 (ne y h).2.2.1.symm).resolve_left h'⟩
    obtain ⟨x, hx, hfx⟩ := exists_fav P b3 A (by rw [← Finset.card_pos]; omega)
    have hxn := ne x (mA x hx).1
    obtain ⟨l, hl⟩ := prefix_step_set h4 P [s, b1] b2 x b3
      (by have := hxn.1.symm; have := hxn.2.1.symm; have := hxn.2.2.1.symm; have := hxn.2.2.2
          simp; tauto)
      ⟨agree x (mA x hx).1 b1 x1 b2 x2, fun hbad => Prefers.asymm hpref hbad.1, trivial⟩
      (by simp; omega) (A.erase x) (by rw [Finset.card_erase_of_mem hx]; omega)
      (by
        intro y hy
        obtain ⟨hyx, hyA⟩ := Finset.mem_erase.1 hy
        have := ne y (mA y hyA).1
        refine ⟨by simp; tauto, fun hbad => Prefers.asymm (mA y hyA).2 hbad.2, hfx y hyA hyx⟩)
    exact ⟨b1, s1, b2, s2, _, hl⟩
  · -- at least five agents below `b2`
    obtain ⟨l, hl⟩ := prefix_step_set h2 P [] s b2 b3 (by simp; tauto) trivial (by simp; omega)
      (Y1.filter fun y => P.Prefers b3 b2 y) hge
      (by
        intro y hy
        obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
        have := ne y h
        exact ⟨by simp; tauto, agree y h b2 x2 b3 x3, h'⟩)
    exact ⟨b2, s2, b3, s3, _, hl⟩

/-- If `K_5(N)` holds for `5 ≤ N ≤ 95`, it holds for every `N ≥ 5`. -/
theorem K5_of_range (h : ∀ N, 5 ≤ N → N ≤ 95 → K 5 N) : ∀ N, 5 ≤ N → K 5 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge N 96 with hlt | hge
    · exact h N hN (by omega)
    · exact K5_step hge (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

/-- If `K_5(N)` holds for `5 ≤ N ≤ 95`, then `T(n)` holds for every `n`. -/
theorem T_of_K5_range (h : ∀ N, 5 ≤ N → N ≤ 95 → K 5 N) (n : ℕ) : T n := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n
    · exact T_small (by omega)
    · exact T_small (by omega)
    · exact T_small (by omega)
    · exact T_small (by omega)
    · exact T_four
    · exact T_five
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    exact (K_self_iff_T (by omega)).1 (K_mono (K5_of_range h N (by omega)) (by omega))

/-! ### `T(n)` gives `P(n)`; the chain of Theorem C; `H(N)`, Lemma 6.3 and Theorem D -/

/-- `T(n)` implies `P(n)`. -/
theorem Ex_of_T {n : ℕ} (h : T n) : Ex n := by
  intro α _ _ hc P
  rcases isEmpty_or_nonempty α with he | ⟨⟨r⟩⟩
  · exact ⟨[], List.nodup_nil, fun a => (he.false a).elim, trivial⟩
  · obtain ⟨l, hl⟩ := h α hc P r
    exact ⟨_, hl⟩

/-- If `K_5(N)` holds for `5 ≤ N ≤ 95`, then `P(n)` holds for every `n`. -/
theorem Ex_of_K5_range (h : ∀ N, 5 ≤ N → N ≤ 95 → K 5 N) (n : ℕ) : Ex n :=
  Ex_of_T (T_of_K5_range h n)

/-- The statements that the searches for `T(18)` and `T(19)` in Table 2 use, from `K_5(12)` and
`K_5(13)`. -/
theorem known_for_start (h12 : K 5 12) (h13 : K 5 13) : K 12 14 ∧ K 12 15 ∧ K 13 16 :=
  ⟨K_of_K_sub_two (t := 5) (m := 12) (N := 14) h12 (by omega) (by omega),
    K_of_K_sub_two (t := 5) (m := 12) (N := 15) h13 (by omega) (by omega),
    K_of_K_sub_three (t := 5) (m := 13) (N := 16) h13 (by omega) (by omega)⟩

/-- `K_7(14)` gives `T(17)`. -/
theorem T17_of_K7 (h : K 7 14) : T 17 :=
  (K_self_iff_T (by omega)).1
    (K_of_K_sub_two (t := 7) (m := 16) (N := 16) h (by omega) (by omega))

/-- Theorem C, first statement: the chain of its proof. The hypotheses are the statements decided
by computer: `hK3` is the part of Proposition 8.1 on `K_3`, `hK5` the lines of Table 2 for
`K_5(10)`, ..., `K_5(13)`, and `hT18`, `hT19` its last two lines. -/
theorem T_le_19 (hK3 : ∀ N, 4 ≤ N → N ≤ 9 → K 3 N) (hK5 : ∀ N, 10 ≤ N → N ≤ 13 → K 5 N)
    (hT18 : T 18) (hT19 : T 19) : ∀ n, n ≤ 19 → T n := by
  have k5 : ∀ N, 5 ≤ N → N ≤ 13 → K 5 N := by
    intro N h1 h2
    rcases Nat.lt_or_ge N 10 with h | h
    · exact K_mono (hK3 N (by omega) (by omega)) (by omega)
    · exact hK5 N h h2
  have k := known_for_start (k5 12 (by omega) (by omega)) (k5 13 (by omega) (by omega))
  intro n hn
  rcases Nat.lt_or_ge n 4 with h | h
  · exact T_small (by omega)
  rcases Nat.lt_or_ge n 15 with h' | h'
  · rcases Nat.lt_or_ge n 6 with h6 | h6
    · have e : n = 4 ∨ n = 5 := by omega
      rcases e with rfl | rfl
      · exact T_four
      · exact T_five
    · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      exact (K_self_iff_T (by omega)).1 (K_mono (k5 N (by omega) (by omega)) (by omega))
  · have e : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl
    · exact (K_self_iff_T (by omega)).1 (K_mono k.1 (by omega))
    · exact (K_self_iff_T (by omega)).1 (K_mono k.2.1 (by omega))
    · exact T_of_K_sub_three (t := 5) (N := 16) (k5 13 (by omega) (by omega)) (by omega)
    · exact hT18
    · exact hT19

/-- Theorem C, second statement: `T(n)` for `n ≤ 19` gives `P(n)` for `n ≤ 22`. -/
theorem Ex_le_22 (hT : ∀ n, n ≤ 19 → T n) : ∀ n, n ≤ 22 → Ex n := by
  intro n hn
  rcases Nat.lt_or_ge n 4 with h | h
  · exact Ex_of_T (hT n (by omega))
  rcases Nat.lt_or_ge n 22 with h' | h'
  · exact P_of_T_sub_two h (hT _ (by omega))
  · obtain rfl : n = 22 := by omega
    exact P_of_T_sub_three (by omega) (by omega) (hT _ (by omega))

/-- Theorem C from the statements decided by computer. -/
theorem theorem_C (hK3 : ∀ N, 4 ≤ N → N ≤ 9 → K 3 N) (hK5 : ∀ N, 10 ≤ N → N ≤ 13 → K 5 N)
    (hT18 : T 18) (hT19 : T 19) : (∀ n, n ≤ 19 → T n) ∧ ∀ n, n ≤ 22 → Ex n :=
  ⟨T_le_19 hK3 hK5 hT18 hT19, Ex_le_22 (T_le_19 hK3 hK5 hT18 hT19)⟩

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

/-- A set of unplaced agents that may follow in either place lies in `D ∩ E`. -/
theorem card_le_card_DE {α : Type} [Fintype α] [DecidableEq α] (P : Profile α) (A : List α)
    (w x v : α) (G : Finset α)
    (hG : ∀ y ∈ G, y ∉ A ++ [w, x, v] ∧ ¬ P.Bad w x v y ∧ P.Prefers v x y) :
    G.card ≤ (setD P A w x v ∩ setE P A w x v).card := by
  refine Finset.card_le_card ?_
  intro y hy
  have := hG y hy
  simp only [setD, setE, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Theorem D(a), first sentence: `H(N)` holds for every `N ≥ 96`. -/
theorem H_of_ge_96 {N : ℕ} (hN : 96 ≤ N) : H N := by
  intro α _ _ hc P s S hs hS
  set Y : Finset α := Finset.univ \ insert s S with hY
  have cY : Y.card = N - 5 := by
    rw [hY, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hs,
      Finset.card_univ]
    omega
  have mY : ∀ y ∈ Y, y ≠ s ∧ y ∉ S := by
    intro y hy; simpa [hY] using hy
  have htrip : ∀ y ∈ Y, ∃ X ∈ S.powersetCard 3,
      (∀ b ∈ X, P.Prefers b y s) ∨ (∀ b ∈ X, P.Prefers b s y) := by
    intro y hy
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun b => P.Prefers b y s)
    rcases Nat.lt_or_ge (S.filter fun b => P.Prefers b y s).card 3 with hlt | hge
    · obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq
        (show 3 ≤ (S.filter fun b => ¬ P.Prefers b y s).card by omega)
      refine ⟨X, Finset.mem_powersetCard.2 ⟨hX.trans (Finset.filter_subset _ _), cX⟩, Or.inr ?_⟩
      intro b hb
      exact (prefers_or P b (mY y hy).1).resolve_left (Finset.mem_filter.1 (hX hb)).2
    · obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq hge
      refine ⟨X, Finset.mem_powersetCard.2 ⟨hX.trans (Finset.filter_subset _ _), cX⟩, Or.inl ?_⟩
      intro b hb
      exact (Finset.mem_filter.1 (hX hb)).2
  choose! g hg1 hg2 using htrip
  obtain ⟨X, hX, hcX⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := 9) (f := g) (t := S.powersetCard 3) hg1 (by rw [Finset.card_powersetCard, hS, cY]; simp [Nat.choose]; omega)
  set Y1 := Y.filter fun y => g y = X with hY1
  have mY1 : ∀ y ∈ Y1, y ∈ Y ∧
      ((∀ b ∈ X, P.Prefers b y s) ∨ (∀ b ∈ X, P.Prefers b s y)) := by
    intro y hy
    obtain ⟨h, e⟩ := Finset.mem_filter.1 hy
    have := hg2 y h
    rw [e] at this
    exact ⟨h, this⟩
  rw [Finset.mem_powersetCard] at hX
  obtain ⟨b1, b2, b3, h12, h13, h23, hpref, hsub⟩ : ∃ b1 b2 b3, b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      P.Prefers b2 b1 b3 ∧ ∀ b, b = b1 ∨ b = b2 ∨ b = b3 → b ∈ X := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hX.2
    rcases prefers_or P y hxz with h | h
    · exact ⟨x, y, z, hxy, hxz, hyz, h, by simp⟩
    · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, h, by simp⟩
  have x1 := hsub b1 (by simp); have x2 := hsub b2 (by simp); have x3 := hsub b3 (by simp)
  have s1 := hX.1 x1; have s2 := hX.1 x2; have s3 := hX.1 x3
  have n1 : s ≠ b1 := fun e => hs (e ▸ s1)
  have n2 : s ≠ b2 := fun e => hs (e ▸ s2)
  have n3 : s ≠ b3 := fun e => hs (e ▸ s3)
  have agree : ∀ y ∈ Y1, ∀ b ∈ X, ∀ b' ∈ X, ¬ P.Bad s b b' y := by
    intro y hy b hb b' hb' hbad
    rcases (mY1 y hy).2 with h | h
    · exact Prefers.asymm hbad.2 (h b' hb')
    · exact Prefers.asymm hbad.1 (h b hb)
  have ne : ∀ y ∈ Y1, y ≠ s ∧ y ≠ b1 ∧ y ≠ b2 ∧ y ≠ b3 := by
    intro y hy
    obtain ⟨h1, h2⟩ := mY y (mY1 y hy).1
    exact ⟨h1, fun e => h2 (e ▸ s1), fun e => h2 (e ▸ s2), fun e => h2 (e ▸ s3)⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Y1) (fun y => P.Prefers b3 b2 y)
  rcases Nat.lt_or_ge (Y1.filter fun y => P.Prefers b3 b2 y).card 5 with hlt | hge
  · -- the prefix `s, b1, b2, x, b3`
    set A := Y1.filter fun y => ¬ P.Prefers b3 b2 y with hA
    have cA : 6 ≤ A.card := by omega
    have mA : ∀ y ∈ A, y ∈ Y1 ∧ P.Prefers b3 y b2 := by
      intro y hy
      obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
      exact ⟨h, (prefers_or P b3 (ne y h).2.2.1.symm).resolve_left h'⟩
    obtain ⟨x, hx, hfx⟩ := exists_fav P b3 A (by rw [← Finset.card_pos]; omega)
    have hxn := ne x (mA x hx).1
    refine ⟨[s, b1], b2, x, b3, ⟨b1, s1, b2, s2, [x, b3], rfl, by simp⟩, ?_, ?_, ?_⟩
    · have := hxn.1.symm; have := hxn.2.1.symm; have := hxn.2.2.1.symm; have := hxn.2.2.2
      simp; tauto
    · exact ⟨agree x (mA x hx).1 b1 x1 b2 x2, fun hbad => Prefers.asymm hpref hbad.1, trivial⟩
    · refine le_trans ?_ (card_le_card_DE P [s, b1] b2 x b3 (A.erase x) ?_)
      · rw [Finset.card_erase_of_mem hx]; omega
      · intro y hy
        obtain ⟨hyx, hyA⟩ := Finset.mem_erase.1 hy
        have := ne y (mA y hyA).1
        exact ⟨by simp; tauto, fun hbad => Prefers.asymm (mA y hyA).2 hbad.2, hfx y hyA hyx⟩
  · -- the prefix `s, b2, b3`
    refine ⟨[], s, b2, b3, ⟨b2, s2, b3, s3, [], rfl, by simp⟩, by simp; tauto, trivial, ?_⟩
    refine le_trans hge (card_le_card_DE P [] s b2 b3 _ ?_)
    intro y hy
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
    have := ne y h
    exact ⟨by simp; tauto, agree y h b2 x2 b3 x3, h'⟩

/-- The step of Lemma 6.3: `H(N)` and `K_5` at `N - 2`, `N - 3`, `N - 4` give `K_5(N)`. -/
theorem K5_of_H {N : ℕ} (hH : H N) (hN : 9 ≤ N) (h2 : K 5 (N - 2)) (h3 : K 5 (N - 3))
    (h4 : K 5 (N - 4)) : K 5 N := by
  intro α _ _ hc P s S hs hS
  obtain ⟨A, w, x, v, ⟨p1, hp1, p2, hp2, l, hA, hl⟩, hnd, hg, h5⟩ := hH α hc P s S hs hS
  have hlen : (A ++ [w, x, v]).length = l.length + 3 := by rw [hA]; simp
  have hK : K 5 (N - (l.length + 2)) := by
    rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    · exact h2
    · exact h3
    · exact h4
    · simp only [List.length_cons] at hl; omega
  obtain ⟨l', hl'⟩ := prefix_step_K hK P A w x v hnd hg (by rw [hc, hlen]; omega) h5
  rw [hA] at hl'
  exact ⟨p1, hp1, p2, hp2, l ++ l', hl'⟩

/-- Lemma 6.3, first sentence: `H(N₁)` implies `H(N)` for `N ≥ N₁`. -/
theorem H_mono {N₁ N : ℕ} (hH : H N₁) (h5 : 5 ≤ N₁) (hN : N₁ ≤ N) : H N := by
  intro α _ _ hc P s S hs hS
  have hSsub : S ⊆ Finset.univ.erase s := by
    intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact hs ha
  obtain ⟨W, hSW, hWs, cW⟩ := Finset.exists_subsuperset_card_eq hSsub (by omega : S.card ≤ N₁)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]; omega)
  have hsW : s ∉ W := fun h => by simpa using hWs h
  have hcS : (S.subtype (· ∈ insert s W)).card = 5 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem, hS]
    exact fun a ha => Finset.mem_insert_of_mem (hSW ha)
  obtain ⟨A, w, x, v, ⟨p1, hp1, p2, hp2, l, hA, hl⟩, hnd, hg, hcard⟩ :=
    hH {a // a ∈ insert s W} (by rw [Fintype.card_coe, Finset.card_insert_of_notMem hsW, cW])
      (restrict P _) ⟨s, Finset.mem_insert_self _ _⟩ (S.subtype _) (by simpa using hs) hcS
  have hmap : A.map Subtype.val ++ [(w : α), (x : α), (v : α)] =
      (A ++ [w, x, v]).map Subtype.val := by simp
  refine ⟨A.map Subtype.val, w, x, v, ⟨p1, by simpa using hp1, p2, by simpa using hp2,
    l.map Subtype.val, ?_, by simpa using hl⟩, ?_, ?_, ?_⟩
  · rw [hmap, hA]; simp
  · rw [hmap]; exact hnd.map Subtype.val_injective
  · rw [hmap]; exact good_restrict P _ _ hg
  · refine hcard.trans ?_
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    simp only [setD, setE, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    obtain ⟨⟨k1, k2⟩, -, k3⟩ := hy'
    have hn : (y' : α) ∉ A.map Subtype.val ++ [(w : α), (x : α), (v : α)] := by
      rw [hmap]
      intro hmem
      obtain ⟨z, hz, hzy⟩ := List.mem_map.1 hmem
      exact k1 (Subtype.val_injective hzy ▸ hz)
    simp only [setD, setE, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    exact ⟨⟨hn, k2⟩, hn, k3⟩

/-- Lemma 6.3, second sentence. -/
theorem K5_of_H_of_range {N₁ : ℕ} (hH : H N₁) (hN₁ : 9 ≤ N₁)
    (h : ∀ N, N₁ - 4 ≤ N → N < N₁ → K 5 N) : ∀ N, N₁ - 4 ≤ N → K 5 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge N N₁ with hlt | hge
    · exact h N hN hlt
    · exact K5_of_H (H_mono hH (by omega) hge) (by omega) (ih _ (by omega) (by omega))
        (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

/-- Theorem D(b). The hypotheses `hK3`, `hK5` are the statements decided by computer, as in
`T_le_19`; `H(14)` is the undecided statement. -/
theorem theorem_D_b (hH : H 14) (hK3 : ∀ N, 4 ≤ N → N ≤ 9 → K 3 N)
    (hK5 : ∀ N, 10 ≤ N → N ≤ 13 → K 5 N) :
    (∀ N, 5 ≤ N → K 5 N) ∧ (∀ n, T n) ∧ ∀ n, Ex n := by
  have k : ∀ N, 5 ≤ N → K 5 N := by
    intro N hN
    rcases Nat.lt_or_ge N 10 with h | h
    · exact K_mono (hK3 N (by omega) (by omega)) (by omega)
    · exact K5_of_H_of_range hH (by omega) (fun M h1 h2 => hK5 M (by omega) (by omega)) N
        (by omega)
  exact ⟨k, T_of_K5_range fun N h1 _ => k N h1, Ex_of_K5_range fun N h1 _ => k N h1⟩

/-- Theorem D(a) as a whole. -/
theorem theorem_D_a : (∀ N, 96 ≤ N → H N) ∧
    ((∀ N, 5 ≤ N → N ≤ 95 → K 5 N) → (∀ N, 5 ≤ N → K 5 N) ∧ (∀ n, T n) ∧ ∀ n, Ex n) :=
  ⟨fun _ h => H_of_ge_96 h, fun h => ⟨K5_of_range h, T_of_K5_range h, Ex_of_K5_range h⟩⟩

end UE05

#print axioms UE05.K_iff_U
#print axioms UE05.K_mono
#print axioms UE05.K_self_iff_T
#print axioms UE05.prefix_step
#print axioms UE05.contains_shape_iff
#print axioms UE05.prefix_step_K
#print axioms UE05.K_of_K_sub_two
#print axioms UE05.T_of_K_sub_three
#print axioms UE05.K_of_K_sub_three
#print axioms UE05.closing_prefix_extends
#print axioms UE05.P_of_T_sub_two
#print axioms UE05.P_of_T_sub_three
#print axioms UE05.T_four
#print axioms UE05.T_five
#print axioms UE05.K5_step
#print axioms UE05.T_of_K5_range
#print axioms UE05.T_small
#print axioms UE05.K5_of_range
#print axioms UE05.Ex_of_T
#print axioms UE05.Ex_of_K5_range
#print axioms UE05.known_for_start
#print axioms UE05.T17_of_K7
#print axioms UE05.T_le_19
#print axioms UE05.Ex_le_22
#print axioms UE05.theorem_C
#print axioms UE05.H_of_ge_96
#print axioms UE05.K5_of_H
#print axioms UE05.H_mono
#print axioms UE05.K5_of_H_of_range
#print axioms UE05.theorem_D_b
#print axioms UE05.theorem_D_a
