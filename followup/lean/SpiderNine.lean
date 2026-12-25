import Mathlib

/-!
The bounds `N*(4) ≥ 10` and `N*(5) ≥ 10` of Theorem 10.3 of the paper: the two circulant profiles
with nine seats of Table 5 have no stable assignment, on the spider with legs 2, 2, 2, 2 and on the
spider with legs 2, 2, 2, 1, 1. A circulant profile does not change when the same residue is added
to every agent, so only the assignments with agent 0 in the centre are listed.
-/

namespace UE05Followup

open Finset

section model

variable {V A R : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The utility of agent `x` in the assignment `π` (seats to agents): the sum of its scores for the
agents on the seats adjacent to its own seat `π.symm x`. -/
def utility [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) (x : A) : R :=
  ∑ w ∈ G.neighborFinset (π.symm x), s x (π w)

/-- The assignment after the agents on the seats `u` and `v` have changed places. -/
def exchange (π : V ≃ A) (u v : V) : V ≃ A := (Equiv.swap u v).trans π

/-- The agents on the adjacent seats `u` and `v` both gain strictly when they change places. -/
def Blocks [AddCommMonoid R] [LT R] (s : A → A → R) (π : V ≃ A) (u v : V) : Prop :=
  G.Adj u v ∧ utility G s π (π u) < utility G s (exchange π u v) (π u) ∧
    utility G s π (π v) < utility G s (exchange π u v) (π v)

/-- No edge blocks. -/
def Stable [AddCommMonoid R] [LT R] (s : A → A → R) (π : V ≃ A) : Prop :=
  ∀ u v, ¬ Blocks G s π u v

/-- The scores of `x` for the agents on the neighbours of the seat `v`, the seat `u` left out. -/
def others [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) (x : A) (v u : V) : R :=
  ∑ w ∈ (G.neighborFinset v).erase u, s x (π w)

omit [Fintype V] in
theorem exchange_apply_of_ne (π : V ≃ A) {u v w : V} (hu : w ≠ u) (hv : w ≠ v) :
    exchange π u v w = π w := by simp [exchange, Equiv.swap_apply_of_ne_of_ne hu hv]

omit [Fintype V] in
@[simp] theorem exchange_left (π : V ≃ A) (u v : V) : exchange π u v u = π v := by simp [exchange]
omit [Fintype V] in
@[simp] theorem exchange_right (π : V ≃ A) (u v : V) : exchange π u v v = π u := by simp [exchange]

omit [Fintype V] in
theorem exchange_comm (π : V ≃ A) (u v : V) : exchange π u v = exchange π v u := by
  simp [exchange, Equiv.swap_comm]

variable {G}

omit [DecidableEq V] in
theorem utility_eq [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) {x : A} {v : V}
    (h : π.symm x = v) : utility G s π x = ∑ w ∈ G.neighborFinset v, s x (π w) := by
  subst h; rfl

theorem utility_before [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) {u v : V} (h : G.Adj u v) :
    utility G s π (π u) = s (π u) (π v) + others G s π (π u) u v := by
  have hv : v ∈ G.neighborFinset u := by simpa using h
  rw [utility_eq s π (π.symm_apply_apply u), others]
  exact (Finset.add_sum_erase _ (fun w => s (π u) (π w)) hv).symm

theorem utility_after [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) {u v : V} (h : G.Adj u v) :
    utility G s (exchange π u v) (π u) = s (π u) (π v) + others G s π (π u) v u := by
  have hu : u ∈ G.neighborFinset v := by simpa using h.symm
  have hs : (exchange π u v).symm (π u) = v := by
    rw [Equiv.symm_apply_eq, exchange_right]
  rw [utility_eq s _ hs, others, ← Finset.add_sum_erase _ _ hu, exchange_left]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
  rw [exchange_apply_of_ne π hw.1 hw.2.ne']

/-- The form of blocking used in the proofs; it holds in every graph, because a common neighbour
of the two seats stays where it is. -/
theorem blocks_iff [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (s : A → A → R)
    (π : V ≃ A) (u v : V) : Blocks G s π u v ↔ G.Adj u v ∧
      others G s π (π u) u v < others G s π (π u) v u ∧
      others G s π (π v) v u < others G s π (π v) u v := by
  unfold Blocks
  refine and_congr_right fun h => ?_
  rw [utility_before s π h, utility_after s π h, utility_before s π h.symm, exchange_comm π u v,
    utility_after s π h.symm, add_lt_add_iff_left, add_lt_add_iff_left]

theorem blocks_comm [AddCommMonoid R] [LT R] (s : A → A → R) (π : V ≃ A) (u v : V) :
    Blocks G s π u v ↔ Blocks G s π v u := by
  unfold Blocks
  rw [G.adj_comm u v, exchange_comm π u v, and_comm (a := utility G s π (π u) < _)]

end model

section spiderNine

/-- Adding the residue `t`. -/
def addRes (t : Fin 9) : Fin 9 ≃ Fin 9 where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t

/-- The assignment `π` with `t` added to every agent. -/
def shift (π : Fin 9 ≃ Fin 9) (t : Fin 9) : Fin 9 ≃ Fin 9 := π.trans (addRes t)

theorem shift_apply (π : Fin 9 ≃ Fin 9) (t u : Fin 9) : shift π t u = π u + t := rfl

/-- If the scores do not change when the same residue is added to both agents, a stable assignment
stays stable when a residue is added to every agent. -/
theorem stable_shift {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj] {s : Fin 9 → Fin 9 → ℤ}
    (hs : ∀ t x y : Fin 9, s (x + t) (y + t) = s x y) (π : Fin 9 ≃ Fin 9) (t : Fin 9)
    (h : Stable G s π) : Stable G s (shift π t) := by
  intro u v hb
  apply h u v
  have e : ∀ a b c : Fin 9,
      others G s (shift π t) (shift π t a) b c = others G s π (π a) b c := by
    intro a b c
    unfold others
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [shift_apply]
    exact hs t (π a) (π w)
  rw [blocks_iff] at hb ⊢
  simp only [e] at hb
  exact hb

/-! ### The spider with legs 2, 2, 2, 2 -/

def spiderAEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (0, 7), (7, 8)]

def spiderA : SimpleGraph (Fin 9) where
  Adj u v := (u, v) ∈ spiderAEdges ∨ (v, u) ∈ spiderAEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel spiderA.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ spiderAEdges ∨ (v, u) ∈ spiderAEdges))

theorem spiderA_isTree : spiderA.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h0 : ∀ v, spiderA.Reachable 0 v := by
      have a1 : spiderA.Adj 0 1 := by decide
      have a2 : spiderA.Adj 1 2 := by decide
      have a3 : spiderA.Adj 0 3 := by decide
      have a4 : spiderA.Adj 3 4 := by decide
      have a5 : spiderA.Adj 0 5 := by decide
      have a6 : spiderA.Adj 5 6 := by decide
      have a7 : spiderA.Adj 0 7 := by decide
      have a8 : spiderA.Adj 7 8 := by decide
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact a1.reachable
      · exact a1.reachable.trans a2.reachable
      · exact a3.reachable
      · exact a3.reachable.trans a4.reachable
      · exact a5.reachable
      · exact a5.reachable.trans a6.reachable
      · exact a7.reachable
      · exact a7.reachable.trans a8.reachable
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem spiderA_maxDegree : spiderA.maxDegree = 4 := by decide +kernel

/-- The scores of agent 0 for the agents 0 to 8: `0` and then `f(1), ..., f(8) = 4, -4, -1, 4, -4,
    -4, 1, -4` of Table 5. -/
def rowA : Fin 9 → ℤ := ![0, 4, -4, -1, 4, -4, -4, 1, -4]

/-- The circulant profile: `x` has for `y` the score of 0 for `y - x` modulo 9. -/
def scoreA (x y : Fin 9) : ℤ := rowA (y - x)

theorem scoreA_shift : ∀ t x y : Fin 9, scoreA (x + t) (y + t) = scoreA x y := by
  decide +kernel

/-- With `c` in the centre and `x, x'` on one leg, the outer edge of this leg blocks. -/
def outA (c x x' : Fin 9) : Prop := scoreA x c < 0 ∧ 0 < scoreA x' c

instance (c x x' : Fin 9) : Decidable (outA c x x') := inferInstanceAs (Decidable (_ ∧ _))

/-- With `c` in the centre, `x, x'` on one leg and `y, z, w` on the seats next to the centre on the
other three legs, the edge from the centre to this leg blocks. -/
def inA (c x x' y z w : Fin 9) : Prop :=
  scoreA c y + (scoreA c z + scoreA c w) < scoreA c x' ∧
    scoreA x x' < scoreA x y + (scoreA x z + scoreA x w)

instance (c x x' y z w : Fin 9) : Decidable (inA c x x' y z w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- With `c, x, x', y, y', z, z'` seated, some edge blocks for both places of the other two
agents. -/
def lastTwoA (c x x' y y' z z' : Fin 9) : Prop :=
  ∀ w, w ∉ [c, x, x', y, y', z, z'] → ∀ w', w' ∉ [c, x, x', y, y', z, z', w] →
    outA c x x' ∨ outA c y y' ∨ outA c z z' ∨ outA c w w' ∨ inA c x x' y z w ∨
      inA c y y' x z w ∨ inA c z z' x y w ∨ inA c w w' x y z

instance (c x x' y y' z z' : Fin 9) : Decidable (lastTwoA c x x' y y' z z') :=
  inferInstanceAs (Decidable (∀ w, w ∉ [c, x, x', y, y', z, z'] →
    ∀ w', w' ∉ [c, x, x', y, y', z, z', w] →
    outA c x x' ∨ outA c y y' ∨ outA c z z' ∨ outA c w w' ∨ inA c x x' y z w ∨
      inA c y y' x z w ∨ inA c z z' x y w ∨ inA c w w' x y z))

def lastFourA (c x x' y y' : Fin 9) : Prop :=
  ∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] → lastTwoA c x x' y y' z z'

instance (c x x' y y' : Fin 9) : Decidable (lastFourA c x x' y y') :=
  inferInstanceAs (Decidable (∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    lastTwoA c x x' y y' z z'))

def lastSixA (c x x' : Fin 9) : Prop :=
  ∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] → lastFourA c x x' y y'

instance (c x x' : Fin 9) : Decidable (lastSixA c x x') :=
  inferInstanceAs (Decidable (∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] →
    lastFourA c x x' y y'))

/-- With `c` in the centre and `x` on seat 1, some edge blocks for all places of the others. -/
def firstA (c x : Fin 9) : Prop := ∀ x', x' ∉ [c, x] → lastSixA c x x'

instance (c x : Fin 9) : Decidable (firstA c x) :=
  inferInstanceAs (Decidable (∀ x', x' ∉ [c, x] → lastSixA c x x'))

/-- With `c` in the centre, some edge blocks in every assignment. -/
def allA (c : Fin 9) : Prop := ∀ x, x ∉ [c] → firstA c x

theorem blockA_1 : firstA 0 1 := by decide +kernel
theorem blockA_2 : firstA 0 2 := by decide +kernel
theorem blockA_3 : firstA 0 3 := by decide +kernel
theorem blockA_4 : firstA 0 4 := by decide +kernel
theorem blockA_5 : firstA 0 5 := by decide +kernel
theorem blockA_6 : firstA 0 6 := by decide +kernel
theorem blockA_7 : firstA 0 7 := by decide +kernel
theorem blockA_8 : firstA 0 8 := by decide +kernel

/-- All 40320 assignments with agent 0 in the centre, in eight parts. -/
theorem allA_zero : allA 0 := by
  intro x hx
  fin_cases x
  · exact absurd (by decide) hx
  · exact blockA_1
  · exact blockA_2
  · exact blockA_3
  · exact blockA_4
  · exact blockA_5
  · exact blockA_6
  · exact blockA_7
  · exact blockA_8

theorem spiderA_unstable_int (π : Fin 9 ≃ Fin 9) : ¬ Stable spiderA scoreA π := by
  intro hπ
  obtain ⟨ρ, h, hc⟩ : ∃ ρ : Fin 9 ≃ Fin 9, Stable spiderA scoreA ρ ∧ ρ 0 = 0 :=
    ⟨shift π (-(π 0)), stable_shift scoreA_shift π _ hπ, by simp [shift_apply]⟩
  have e01 : (spiderA.neighborFinset 0).erase 1 = {3, 5, 7} := by decide +kernel
  have e03 : (spiderA.neighborFinset 0).erase 3 = {1, 5, 7} := by decide +kernel
  have e05 : (spiderA.neighborFinset 0).erase 5 = {1, 3, 7} := by decide +kernel
  have e07 : (spiderA.neighborFinset 0).erase 7 = {1, 3, 5} := by decide +kernel
  have e10 : (spiderA.neighborFinset 1).erase 0 = {2} := by decide +kernel
  have e30 : (spiderA.neighborFinset 3).erase 0 = {4} := by decide +kernel
  have e50 : (spiderA.neighborFinset 5).erase 0 = {6} := by decide +kernel
  have e70 : (spiderA.neighborFinset 7).erase 0 = {8} := by decide +kernel
  have e12 : (spiderA.neighborFinset 1).erase 2 = {0} := by decide +kernel
  have e34 : (spiderA.neighborFinset 3).erase 4 = {0} := by decide +kernel
  have e56 : (spiderA.neighborFinset 5).erase 6 = {0} := by decide +kernel
  have e78 : (spiderA.neighborFinset 7).erase 8 = {0} := by decide +kernel
  have e21 : (spiderA.neighborFinset 2).erase 1 = ∅ := by decide +kernel
  have e43 : (spiderA.neighborFinset 4).erase 3 = ∅ := by decide +kernel
  have e65 : (spiderA.neighborFinset 6).erase 5 = ∅ := by decide +kernel
  have e87 : (spiderA.neighborFinset 8).erase 7 = ∅ := by decide +kernel
  have h01 := h 0 1
  have h12 := h 1 2
  have h03 := h 0 3
  have h34 := h 3 4
  have h05 := h 0 5
  have h56 := h 5 6
  have h07 := h 0 7
  have h78 := h 7 8
  have p357 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({3, 5, 7} : Finset (Fin 9)), f w = f 3 + (f 5 + f 7) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p157 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 5, 7} : Finset (Fin 9)), f w = f 1 + (f 5 + f 7) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p137 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 3, 7} : Finset (Fin 9)), f w = f 1 + (f 3 + f 7) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p135 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 3, 5} : Finset (Fin 9)), f w = f 1 + (f 3 + f 5) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [blocks_iff, others, others, others, others, e01, e10, p357, p357, Finset.sum_singleton,
      Finset.sum_singleton] at h01
  rw [blocks_iff, others, others, others, others, e03, e30, p157, p157, Finset.sum_singleton,
      Finset.sum_singleton] at h03
  rw [blocks_iff, others, others, others, others, e05, e50, p137, p137, Finset.sum_singleton,
      Finset.sum_singleton] at h05
  rw [blocks_iff, others, others, others, others, e07, e70, p135, p135, Finset.sum_singleton,
      Finset.sum_singleton] at h07
  rw [blocks_iff, others, others, others, others, e12, e21, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h12
  rw [blocks_iff, others, others, others, others, e34, e43, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h34
  rw [blocks_iff, others, others, others, others, e56, e65, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h56
  rw [blocks_iff, others, others, others, others, e78, e87, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h78
  have a01 : spiderA.Adj 0 1 := by decide
  have a12 : spiderA.Adj 1 2 := by decide
  have a03 : spiderA.Adj 0 3 := by decide
  have a34 : spiderA.Adj 3 4 := by decide
  have a05 : spiderA.Adj 0 5 := by decide
  have a56 : spiderA.Adj 5 6 := by decide
  have a07 : spiderA.Adj 0 7 := by decide
  have a78 : spiderA.Adj 7 8 := by decide
  have key0 : allA (ρ 0) := by rw [hc]; exact allA_zero
  have key := key0 (ρ 1) (by simp) (ρ 2) (by simp) (ρ 3) (by simp) (ρ 4) (by simp)
    (ρ 5) (by simp) (ρ 6) (by simp) (ρ 7) (by simp) (ρ 8) (by simp)
  rcases key with k | k | k | k | k | k | k | k
  · exact h12 ⟨a12, k⟩
  · exact h34 ⟨a34, k⟩
  · exact h56 ⟨a56, k⟩
  · exact h78 ⟨a78, k⟩
  · exact h01 ⟨a01, k⟩
  · exact h03 ⟨a03, k⟩
  · exact h05 ⟨a05, k⟩
  · exact h07 ⟨a07, k⟩

/-- Theorem 10.3, `N*(4) ≥ 10`: the spider with legs 2, 2, 2,
    2 is a tree with nine seats and maximum
degree 4, and there is a profile of nine agents with integer scores of absolute value at most 4
for which no assignment on it is stable. -/
theorem spiderA_unstable :
    spiderA.IsTree ∧ spiderA.maxDegree = 4 ∧
      ∃ s : Fin 9 → Fin 9 → ℝ, (∀ x y, ∃ k : ℤ, |k| ≤ 4 ∧ s x y = k) ∧
        ∀ π : Fin 9 ≃ Fin 9, ¬ Stable spiderA s π := by
  refine ⟨spiderA_isTree, spiderA_maxDegree, fun x y => (scoreA x y : ℝ),
    fun x y => ⟨scoreA x y, ?_, rfl⟩, fun π h => spiderA_unstable_int π fun u v hb => h u v ?_⟩
  · revert x y; decide +kernel
  · rw [blocks_iff] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · have := hb.2.1; simp only [others] at this ⊢; exact_mod_cast this
    · have := hb.2.2; simp only [others] at this ⊢; exact_mod_cast this

/-! ### The spider with legs 2, 2, 2, 1, 1 -/

def spiderBEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (0, 7), (0, 8)]

def spiderB : SimpleGraph (Fin 9) where
  Adj u v := (u, v) ∈ spiderBEdges ∨ (v, u) ∈ spiderBEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel spiderB.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ spiderBEdges ∨ (v, u) ∈ spiderBEdges))

theorem spiderB_isTree : spiderB.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h0 : ∀ v, spiderB.Reachable 0 v := by
      have a1 : spiderB.Adj 0 1 := by decide
      have a2 : spiderB.Adj 1 2 := by decide
      have a3 : spiderB.Adj 0 3 := by decide
      have a4 : spiderB.Adj 3 4 := by decide
      have a5 : spiderB.Adj 0 5 := by decide
      have a6 : spiderB.Adj 5 6 := by decide
      have a7 : spiderB.Adj 0 7 := by decide
      have a8 : spiderB.Adj 0 8 := by decide
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact a1.reachable
      · exact a1.reachable.trans a2.reachable
      · exact a3.reachable
      · exact a3.reachable.trans a4.reachable
      · exact a5.reachable
      · exact a5.reachable.trans a6.reachable
      · exact a7.reachable
      · exact a8.reachable
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem spiderB_maxDegree : spiderB.maxDegree = 5 := by decide +kernel

/-- The scores of agent 0 for the agents 0 to 8: `0` and then `f(1), ..., f(8) = 4, -1, -1, -1,
    -1, -1, -1, -4` of Table 5. -/
def rowB : Fin 9 → ℤ := ![0, 4, -1, -1, -1, -1, -1, -1, -4]

/-- The circulant profile: `x` has for `y` the score of 0 for `y - x` modulo 9. -/
def scoreB (x y : Fin 9) : ℤ := rowB (y - x)

theorem scoreB_shift : ∀ t x y : Fin 9, scoreB (x + t) (y + t) = scoreB x y := by
  decide +kernel

/-- With `c` in the centre and `x, x'` on one long leg, the outer edge of this leg blocks. -/
def outB (c x x' : Fin 9) : Prop := scoreB x c < 0 ∧ 0 < scoreB x' c

instance (c x x' : Fin 9) : Decidable (outB c x x') := inferInstanceAs (Decidable (_ ∧ _))

/-- With `c` in the centre, `x, x'` on one long leg, `y, z` on the seats next to the centre on the
other two long legs and `l, l'` on the two leaves at the centre, the edge from the centre to the
first leg blocks. -/
def inB (c x x' y z l l' : Fin 9) : Prop :=
  scoreB c y + (scoreB c z + (scoreB c l + scoreB c l')) < scoreB c x' ∧
    scoreB x x' < scoreB x y + (scoreB x z + (scoreB x l + scoreB x l'))

instance (c x x' y z l l' : Fin 9) : Decidable (inB c x x' y z l l') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- With `c` in the centre, `x, y, z` next to the centre on the long legs and `l,
    l'` on the leaves at
the centre, the edge from the centre to the seat of `l` blocks. -/
def leafB (c x y z l l' : Fin 9) : Prop :=
  scoreB c x + (scoreB c y + (scoreB c z + scoreB c l')) < 0 ∧
    0 < scoreB l x + (scoreB l y + (scoreB l z + scoreB l l'))

instance (c x y z l l' : Fin 9) : Decidable (leafB c x y z l l') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- With `c, x, x', y, y', z, z'` seated, some edge blocks for both places of the other two
agents. -/
def lastTwoB (c x x' y y' z z' : Fin 9) : Prop :=
  ∀ l, l ∉ [c, x, x', y, y', z, z'] → ∀ l', l' ∉ [c, x, x', y, y', z, z', l] →
    outB c x x' ∨ outB c y y' ∨ outB c z z' ∨ inB c x x' y z l l' ∨ inB c y y' x z l l' ∨
      inB c z z' x y l l' ∨ leafB c x y z l l' ∨ leafB c x y z l' l

instance (c x x' y y' z z' : Fin 9) : Decidable (lastTwoB c x x' y y' z z') :=
  inferInstanceAs (Decidable (∀ l, l ∉ [c, x, x', y, y', z, z'] →
    ∀ l', l' ∉ [c, x, x', y, y', z, z', l] →
    outB c x x' ∨ outB c y y' ∨ outB c z z' ∨ inB c x x' y z l l' ∨ inB c y y' x z l l' ∨
      inB c z z' x y l l' ∨ leafB c x y z l l' ∨ leafB c x y z l' l))

def lastFourB (c x x' y y' : Fin 9) : Prop :=
  ∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] → lastTwoB c x x' y y' z z'

instance (c x x' y y' : Fin 9) : Decidable (lastFourB c x x' y y') :=
  inferInstanceAs (Decidable (∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    lastTwoB c x x' y y' z z'))

def lastSixB (c x x' : Fin 9) : Prop :=
  ∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] → lastFourB c x x' y y'

instance (c x x' : Fin 9) : Decidable (lastSixB c x x') :=
  inferInstanceAs (Decidable (∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] →
    lastFourB c x x' y y'))

/-- With `c` in the centre and `x` on seat 1, some edge blocks for all places of the others. -/
def firstB (c x : Fin 9) : Prop := ∀ x', x' ∉ [c, x] → lastSixB c x x'

instance (c x : Fin 9) : Decidable (firstB c x) :=
  inferInstanceAs (Decidable (∀ x', x' ∉ [c, x] → lastSixB c x x'))

/-- With `c` in the centre, some edge blocks in every assignment. -/
def allB (c : Fin 9) : Prop := ∀ x, x ∉ [c] → firstB c x

theorem blockB_1 : firstB 0 1 := by decide +kernel
theorem blockB_2 : firstB 0 2 := by decide +kernel
theorem blockB_3 : firstB 0 3 := by decide +kernel
theorem blockB_4 : firstB 0 4 := by decide +kernel
theorem blockB_5 : firstB 0 5 := by decide +kernel
theorem blockB_6 : firstB 0 6 := by decide +kernel
theorem blockB_7 : firstB 0 7 := by decide +kernel
theorem blockB_8 : firstB 0 8 := by decide +kernel

/-- All 40320 assignments with agent 0 in the centre, in eight parts. -/
theorem allB_zero : allB 0 := by
  intro x hx
  fin_cases x
  · exact absurd (by decide) hx
  · exact blockB_1
  · exact blockB_2
  · exact blockB_3
  · exact blockB_4
  · exact blockB_5
  · exact blockB_6
  · exact blockB_7
  · exact blockB_8

theorem spiderB_unstable_int (π : Fin 9 ≃ Fin 9) : ¬ Stable spiderB scoreB π := by
  intro hπ
  obtain ⟨ρ, h, hc⟩ : ∃ ρ : Fin 9 ≃ Fin 9, Stable spiderB scoreB ρ ∧ ρ 0 = 0 :=
    ⟨shift π (-(π 0)), stable_shift scoreB_shift π _ hπ, by simp [shift_apply]⟩
  have e01 : (spiderB.neighborFinset 0).erase 1 = {3, 5, 7, 8} := by decide +kernel
  have e03 : (spiderB.neighborFinset 0).erase 3 = {1, 5, 7, 8} := by decide +kernel
  have e05 : (spiderB.neighborFinset 0).erase 5 = {1, 3, 7, 8} := by decide +kernel
  have e07 : (spiderB.neighborFinset 0).erase 7 = {1, 3, 5, 8} := by decide +kernel
  have e08 : (spiderB.neighborFinset 0).erase 8 = {1, 3, 5, 7} := by decide +kernel
  have e10 : (spiderB.neighborFinset 1).erase 0 = {2} := by decide +kernel
  have e30 : (spiderB.neighborFinset 3).erase 0 = {4} := by decide +kernel
  have e50 : (spiderB.neighborFinset 5).erase 0 = {6} := by decide +kernel
  have e70 : (spiderB.neighborFinset 7).erase 0 = ∅ := by decide +kernel
  have e80 : (spiderB.neighborFinset 8).erase 0 = ∅ := by decide +kernel
  have e12 : (spiderB.neighborFinset 1).erase 2 = {0} := by decide +kernel
  have e34 : (spiderB.neighborFinset 3).erase 4 = {0} := by decide +kernel
  have e56 : (spiderB.neighborFinset 5).erase 6 = {0} := by decide +kernel
  have e21 : (spiderB.neighborFinset 2).erase 1 = ∅ := by decide +kernel
  have e43 : (spiderB.neighborFinset 4).erase 3 = ∅ := by decide +kernel
  have e65 : (spiderB.neighborFinset 6).erase 5 = ∅ := by decide +kernel
  have h01 := h 0 1
  have h12 := h 1 2
  have h03 := h 0 3
  have h34 := h 3 4
  have h05 := h 0 5
  have h56 := h 5 6
  have h07 := h 0 7
  have h08 := h 0 8
  have p3578 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({3, 5, 7, 8} : Finset (Fin 9)), f w
      = f 3 + (f 5 + (f 7 + f 8)) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
  have p1578 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 5, 7, 8} : Finset (Fin 9)), f w
      = f 1 + (f 5 + (f 7 + f 8)) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
  have p1378 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 3, 7, 8} : Finset (Fin 9)), f w
      = f 1 + (f 3 + (f 7 + f 8)) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
  have p1358 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 3, 5, 8} : Finset (Fin 9)), f w
      = f 1 + (f 3 + (f 5 + f 8)) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
  have p1357 : ∀ f : Fin 9 → ℤ, ∑ w ∈ ({1, 3, 5, 7} : Finset (Fin 9)), f w
      = f 1 + (f 3 + (f 5 + f 7)) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
  rw [blocks_iff, others, others, others, others, e01, e10, p3578, p3578, Finset.sum_singleton,
      Finset.sum_singleton] at h01
  rw [blocks_iff, others, others, others, others, e03, e30, p1578, p1578, Finset.sum_singleton,
      Finset.sum_singleton] at h03
  rw [blocks_iff, others, others, others, others, e05, e50, p1378, p1378, Finset.sum_singleton,
      Finset.sum_singleton] at h05
  rw [blocks_iff, others, others, others, others, e07, e70, p1358, p1358, Finset.sum_empty,
      Finset.sum_empty] at h07
  rw [blocks_iff, others, others, others, others, e08, e80, p1357, p1357, Finset.sum_empty,
      Finset.sum_empty] at h08
  rw [blocks_iff, others, others, others, others, e12, e21, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h12
  rw [blocks_iff, others, others, others, others, e34, e43, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h34
  rw [blocks_iff, others, others, others, others, e56, e65, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h56
  have a01 : spiderB.Adj 0 1 := by decide
  have a12 : spiderB.Adj 1 2 := by decide
  have a03 : spiderB.Adj 0 3 := by decide
  have a34 : spiderB.Adj 3 4 := by decide
  have a05 : spiderB.Adj 0 5 := by decide
  have a56 : spiderB.Adj 5 6 := by decide
  have a07 : spiderB.Adj 0 7 := by decide
  have a08 : spiderB.Adj 0 8 := by decide
  have key0 : allB (ρ 0) := by rw [hc]; exact allB_zero
  have key := key0 (ρ 1) (by simp) (ρ 2) (by simp) (ρ 3) (by simp) (ρ 4) (by simp)
    (ρ 5) (by simp) (ρ 6) (by simp) (ρ 7) (by simp) (ρ 8) (by simp)
  rcases key with k | k | k | k | k | k | k | k
  · exact h12 ⟨a12, k⟩
  · exact h34 ⟨a34, k⟩
  · exact h56 ⟨a56, k⟩
  · exact h01 ⟨a01, k⟩
  · exact h03 ⟨a03, k⟩
  · exact h05 ⟨a05, k⟩
  · exact h07 ⟨a07, k⟩
  · exact h08 ⟨a08, k⟩

/-- Theorem 10.3, `N*(5) ≥ 10`: the spider with legs 2, 2, 2, 1, 1 is a tree with nine seats and
maximum degree 5, and there is a profile of nine agents with integer scores of absolute value at
most 4 for which no assignment on it is stable. -/
theorem spiderB_unstable :
    spiderB.IsTree ∧ spiderB.maxDegree = 5 ∧
      ∃ s : Fin 9 → Fin 9 → ℝ, (∀ x y, ∃ k : ℤ, |k| ≤ 4 ∧ s x y = k) ∧
        ∀ π : Fin 9 ≃ Fin 9, ¬ Stable spiderB s π := by
  refine ⟨spiderB_isTree, spiderB_maxDegree, fun x y => (scoreB x y : ℝ),
    fun x y => ⟨scoreB x y, ?_, rfl⟩, fun π h => spiderB_unstable_int π fun u v hb => h u v ?_⟩
  · revert x y; decide +kernel
  · rw [blocks_iff] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · have := hb.2.1; simp only [others] at this ⊢; exact_mod_cast this
    · have := hb.2.2; simp only [others] at this ⊢; exact_mod_cast this

end spiderNine

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.stable_shift
#print axioms UE05Followup.allA_zero
#print axioms UE05Followup.spiderA_unstable
#print axioms UE05Followup.allB_zero
#print axioms UE05Followup.spiderB_unstable
