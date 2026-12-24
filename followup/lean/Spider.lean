import Mathlib

/-!
A tree with seven seats and maximum degree 3 and an integer profile without a stable assignment.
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

section spider

/-- The centre 0 and three legs of length two: 0-1-2, 0-3-4, 0-5-6. -/
def spiderEdges : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

def spider : SimpleGraph (Fin 7) where
  Adj u v := (u, v) ∈ spiderEdges ∨ (v, u) ∈ spiderEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel spider.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ spiderEdges ∨ (v, u) ∈ spiderEdges))

theorem spider_isTree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h0 : ∀ v, spider.Reachable 0 v := by
      have a1 : spider.Adj 0 1 := by decide
      have a2 : spider.Adj 1 2 := by decide
      have a3 : spider.Adj 0 3 := by decide
      have a4 : spider.Adj 3 4 := by decide
      have a5 : spider.Adj 0 5 := by decide
      have a6 : spider.Adj 5 6 := by decide
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact a1.reachable
      · exact a1.reachable.trans a2.reachable
      · exact a3.reachable
      · exact a3.reachable.trans a4.reachable
      · exact a5.reachable
      · exact a5.reachable.trans a6.reachable
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem spider_maxDegree : spider.maxDegree = 3 := by decide +kernel

/-- The scores of agent 0 for the agents 0 to 6. -/
def row : Fin 7 → ℤ := ![0, 1, 1, 4, -1, -1, -4]

/-- The circulant profile: `x` has for `y` the score of 0 for `y - x` modulo 7. -/
def score (x y : Fin 7) : ℤ := row (y - x)

/-- With `c` in the centre, `x, x'` on one leg, `y` and `z` on the seats next to the centre on the
other two legs, one of the two edges of the first leg blocks. -/
def legBlocks (c x x' y z : Fin 7) : Prop :=
  (score c y + score c z < score c x' ∧ score x x' < score x y + score x z) ∨
    (score x c < 0 ∧ 0 < score x' c)

instance (c x x' y z : Fin 7) : Decidable (legBlocks c x x' y z) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- With `c, x, x', y, y'` seated, some edge blocks for all places of the other two agents. -/
def lastTwo (c x x' y y' : Fin 7) : Prop :=
  ∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    legBlocks c x x' y z ∨ legBlocks c y y' x z ∨ legBlocks c z z' x y

instance (c x x' y y' : Fin 7) : Decidable (lastTwo c x x' y y') :=
  inferInstanceAs (Decidable (∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    legBlocks c x x' y z ∨ legBlocks c y y' x z ∨ legBlocks c z z' x y))

/-- With `c, x, x'` seated, some edge blocks for all places of the other four agents. -/
def lastFour (c x x' : Fin 7) : Prop :=
  ∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] → lastTwo c x x' y y'

instance (c x x' : Fin 7) : Decidable (lastFour c x x') :=
  inferInstanceAs (Decidable (∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] →
    lastTwo c x x' y y'))

/-- All 5040 assignments. -/
theorem all_block : ∀ c x : Fin 7, x ∉ [c] → ∀ x', x' ∉ [c, x] → lastFour c x x' := by
  decide +kernel

theorem spider_unstable_int (π : Fin 7 ≃ Fin 7) : ¬ Stable spider score π := by
  intro h
  have e01 : (spider.neighborFinset 0).erase 1 = {3, 5} := by decide +kernel
  have e03 : (spider.neighborFinset 0).erase 3 = {1, 5} := by decide +kernel
  have e05 : (spider.neighborFinset 0).erase 5 = {1, 3} := by decide +kernel
  have e10 : (spider.neighborFinset 1).erase 0 = {2} := by decide +kernel
  have e30 : (spider.neighborFinset 3).erase 0 = {4} := by decide +kernel
  have e50 : (spider.neighborFinset 5).erase 0 = {6} := by decide +kernel
  have e12 : (spider.neighborFinset 1).erase 2 = {0} := by decide +kernel
  have e34 : (spider.neighborFinset 3).erase 4 = {0} := by decide +kernel
  have e56 : (spider.neighborFinset 5).erase 6 = {0} := by decide +kernel
  have e21 : (spider.neighborFinset 2).erase 1 = ∅ := by decide +kernel
  have e43 : (spider.neighborFinset 4).erase 3 = ∅ := by decide +kernel
  have e65 : (spider.neighborFinset 6).erase 5 = ∅ := by decide +kernel
  have h01 := h 0 1
  have h03 := h 0 3
  have h05 := h 0 5
  have h12 := h 1 2
  have h34 := h 3 4
  have h56 := h 5 6
  have p35 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({3, 5} : Finset (Fin 7)), f w = f 3 + f 5 :=
    fun f => Finset.sum_pair (by decide)
  have p15 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({1, 5} : Finset (Fin 7)), f w = f 1 + f 5 :=
    fun f => Finset.sum_pair (by decide)
  have p13 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({1, 3} : Finset (Fin 7)), f w = f 1 + f 3 :=
    fun f => Finset.sum_pair (by decide)
  rw [blocks_iff, others, others, others, others, e01, e10, p35, p35, Finset.sum_singleton,
    Finset.sum_singleton] at h01
  rw [blocks_iff, others, others, others, others, e03, e30, p15, p15, Finset.sum_singleton,
    Finset.sum_singleton] at h03
  rw [blocks_iff, others, others, others, others, e05, e50, p13, p13, Finset.sum_singleton,
    Finset.sum_singleton] at h05
  rw [blocks_iff, others, others, others, others, e12, e21, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h12
  rw [blocks_iff, others, others, others, others, e34, e43, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h34
  rw [blocks_iff, others, others, others, others, e56, e65, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h56
  have a01 : spider.Adj 0 1 := by decide
  have a03 : spider.Adj 0 3 := by decide
  have a05 : spider.Adj 0 5 := by decide
  have a12 : spider.Adj 1 2 := by decide
  have a34 : spider.Adj 3 4 := by decide
  have a56 : spider.Adj 5 6 := by decide
  have key := all_block (π 0) (π 1) (by simp) (π 2) (by simp) (π 3) (by simp) (π 4) (by simp)
    (π 5) (by simp) (π 6) (by simp)
  rcases key with (k | k) | (k | k) | (k | k)
  · exact h01 ⟨a01, k⟩
  · exact h12 ⟨a12, k⟩
  · exact h03 ⟨a03, k⟩
  · exact h34 ⟨a34, k⟩
  · exact h05 ⟨a05, k⟩
  · exact h56 ⟨a56, k⟩

/-- There are a tree with seven seats and maximum degree 3 and a profile of seven agents with
integer scores for which no assignment is stable. -/
theorem spider_seven_seats_unstable :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj), G.IsTree ∧ G.maxDegree = 3 ∧
      ∃ s : Fin 7 → Fin 7 → ℝ, (∀ x y, ∃ k : ℤ, |k| ≤ 4 ∧ s x y = k) ∧
        ∀ π : Fin 7 ≃ Fin 7, ¬ Stable G s π := by
  refine ⟨spider, inferInstance, spider_isTree, spider_maxDegree, fun x y => (score x y : ℝ),
    fun x y => ⟨score x y, ?_, rfl⟩, fun π h => spider_unstable_int π fun u v hb => h u v ?_⟩
  · revert x y; decide +kernel
  · rw [blocks_iff] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · have := hb.2.1; simp only [others] at this ⊢; exact_mod_cast this
    · have := hb.2.2; simp only [others] at this ⊢; exact_mod_cast this

end spider

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.spider_isTree
#print axioms UE05Followup.spider_maxDegree
#print axioms UE05Followup.spider_seven_seats_unstable
#print axioms UE05Followup.all_block
