import Mathlib

/-!
The profile after Proposition 10.5 of the paper: on the spider with legs 2, 2, 1, 1 (seven seats)
the circulant profile with `f(1), ..., f(6) = 1, 1, -1, 1, -1, -1` has no stable assignment.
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

section spiderSigned

/-- The centre 0, two legs of length two, 0-1-2 and 0-3-4, and the two leaves 5 and 6. -/
def spider4Edges : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (0, 6)]

def spider4 : SimpleGraph (Fin 7) where
  Adj u v := (u, v) ∈ spider4Edges ∨ (v, u) ∈ spider4Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel spider4.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ spider4Edges ∨ (v, u) ∈ spider4Edges))

theorem spider4_isTree : spider4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h0 : ∀ v, spider4.Reachable 0 v := by
      have a1 : spider4.Adj 0 1 := by decide
      have a2 : spider4.Adj 1 2 := by decide
      have a3 : spider4.Adj 0 3 := by decide
      have a4 : spider4.Adj 3 4 := by decide
      have a5 : spider4.Adj 0 5 := by decide
      have a6 : spider4.Adj 0 6 := by decide
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact a1.reachable
      · exact a1.reachable.trans a2.reachable
      · exact a3.reachable
      · exact a3.reachable.trans a4.reachable
      · exact a5.reachable
      · exact a6.reachable
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem spider4_maxDegree : spider4.maxDegree = 4 := by decide +kernel

/-- The scores of agent 0 for the agents 0 to 6. -/
def row4 : Fin 7 → ℤ := ![0, 1, 1, -1, 1, -1, -1]

/-- The circulant profile: `x` has for `y` the score of 0 for `y - x` modulo 7. -/
def score4 (x y : Fin 7) : ℤ := row4 (y - x)

theorem score4_values : ∀ x y : Fin 7, score4 x y = -1 ∨ score4 x y = 0 ∨ score4 x y = 1 := by
  decide +kernel

/-- With `c` in the centre, `x, x'` on one long leg, `y` on the seat next to the centre on the other
long leg and `z, z'` on the two leaves at the centre, one of the two edges of the first leg
blocks. -/
def legBlocks4 (c x x' y z z' : Fin 7) : Prop :=
  (score4 c y + (score4 c z + score4 c z') < score4 c x' ∧
      score4 x x' < score4 x y + (score4 x z + score4 x z')) ∨
    (score4 x c < 0 ∧ 0 < score4 x' c)

instance (c x x' y z z' : Fin 7) : Decidable (legBlocks4 c x x' y z z') :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- With `c` in the centre, `x` and `y` next to the centre on the long legs, `z` and `z'` on the
leaves at the centre, the edge from the centre to the seat of `z` blocks. -/
def leafBlocks4 (c x y z z' : Fin 7) : Prop :=
  score4 c x + (score4 c y + score4 c z') < 0 ∧ 0 < score4 z x + (score4 z y + score4 z z')

instance (c x y z z' : Fin 7) : Decidable (leafBlocks4 c x y z z') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- With `c, x, x', y, y'` seated, some edge blocks for both places of the other two agents. -/
def lastTwo4 (c x x' y y' : Fin 7) : Prop :=
  ∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    legBlocks4 c x x' y z z' ∨ legBlocks4 c y y' x z z' ∨ leafBlocks4 c x y z z' ∨
      leafBlocks4 c x y z' z

instance (c x x' y y' : Fin 7) : Decidable (lastTwo4 c x x' y y') :=
  inferInstanceAs (Decidable (∀ z, z ∉ [c, x, x', y, y'] → ∀ z', z' ∉ [c, x, x', y, y', z] →
    legBlocks4 c x x' y z z' ∨ legBlocks4 c y y' x z z' ∨ leafBlocks4 c x y z z' ∨
      leafBlocks4 c x y z' z))

/-- With `c, x, x'` seated, some edge blocks for all places of the other four agents. -/
def lastFour4 (c x x' : Fin 7) : Prop :=
  ∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] → lastTwo4 c x x' y y'

instance (c x x' : Fin 7) : Decidable (lastFour4 c x x') :=
  inferInstanceAs (Decidable (∀ y, y ∉ [c, x, x'] → ∀ y', y' ∉ [c, x, x', y] →
    lastTwo4 c x x' y y'))

/-- All 5040 assignments. -/
theorem all_block4 : ∀ c x : Fin 7, x ∉ [c] → ∀ x', x' ∉ [c, x] → lastFour4 c x x' := by
  decide +kernel

theorem spider4_unstable_int (π : Fin 7 ≃ Fin 7) : ¬ Stable spider4 score4 π := by
  intro h
  have e01 : (spider4.neighborFinset 0).erase 1 = {3, 5, 6} := by decide +kernel
  have e03 : (spider4.neighborFinset 0).erase 3 = {1, 5, 6} := by decide +kernel
  have e05 : (spider4.neighborFinset 0).erase 5 = {1, 3, 6} := by decide +kernel
  have e06 : (spider4.neighborFinset 0).erase 6 = {1, 3, 5} := by decide +kernel
  have e10 : (spider4.neighborFinset 1).erase 0 = {2} := by decide +kernel
  have e30 : (spider4.neighborFinset 3).erase 0 = {4} := by decide +kernel
  have e50 : (spider4.neighborFinset 5).erase 0 = ∅ := by decide +kernel
  have e60 : (spider4.neighborFinset 6).erase 0 = ∅ := by decide +kernel
  have e12 : (spider4.neighborFinset 1).erase 2 = {0} := by decide +kernel
  have e34 : (spider4.neighborFinset 3).erase 4 = {0} := by decide +kernel
  have e21 : (spider4.neighborFinset 2).erase 1 = ∅ := by decide +kernel
  have e43 : (spider4.neighborFinset 4).erase 3 = ∅ := by decide +kernel
  have h01 := h 0 1
  have h03 := h 0 3
  have h05 := h 0 5
  have h06 := h 0 6
  have h12 := h 1 2
  have h34 := h 3 4
  have p356 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({3, 5, 6} : Finset (Fin 7)), f w = f 3 + (f 5 + f 6) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p156 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({1, 5, 6} : Finset (Fin 7)), f w = f 1 + (f 5 + f 6) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p136 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({1, 3, 6} : Finset (Fin 7)), f w = f 1 + (f 3 + f 6) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have p135 : ∀ f : Fin 7 → ℤ, ∑ w ∈ ({1, 3, 5} : Finset (Fin 7)), f w = f 1 + (f 3 + f 5) :=
    fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [blocks_iff, others, others, others, others, e01, e10, p356, p356, Finset.sum_singleton,
    Finset.sum_singleton] at h01
  rw [blocks_iff, others, others, others, others, e03, e30, p156, p156, Finset.sum_singleton,
    Finset.sum_singleton] at h03
  rw [blocks_iff, others, others, others, others, e05, e50, p136, p136, Finset.sum_empty,
    Finset.sum_empty] at h05
  rw [blocks_iff, others, others, others, others, e06, e60, p135, p135, Finset.sum_empty,
    Finset.sum_empty] at h06
  rw [blocks_iff, others, others, others, others, e12, e21, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h12
  rw [blocks_iff, others, others, others, others, e34, e43, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty] at h34
  have a01 : spider4.Adj 0 1 := by decide
  have a03 : spider4.Adj 0 3 := by decide
  have a05 : spider4.Adj 0 5 := by decide
  have a06 : spider4.Adj 0 6 := by decide
  have a12 : spider4.Adj 1 2 := by decide
  have a34 : spider4.Adj 3 4 := by decide
  have key := all_block4 (π 0) (π 1) (by simp) (π 2) (by simp) (π 3) (by simp) (π 4) (by simp)
    (π 5) (by simp) (π 6) (by simp)
  rcases key with (k | k) | (k | k) | k | k
  · exact h01 ⟨a01, k⟩
  · exact h12 ⟨a12, k⟩
  · exact h03 ⟨a03, k⟩
  · exact h34 ⟨a34, k⟩
  · exact h05 ⟨a05, k⟩
  · exact h06 ⟨a06, k⟩

/-- The spider with legs 2, 2, 1, 1 is a tree with seven seats, and there is a profile of seven
agents with scores in `{-1, 0, 1}` for which no assignment on it is stable. -/
theorem spider_2211_unstable :
    spider4.IsTree ∧ ∃ s : Fin 7 → Fin 7 → ℝ, (∀ x y, s x y = -1 ∨ s x y = 0 ∨ s x y = 1) ∧
      ∀ π : Fin 7 ≃ Fin 7, ¬ Stable spider4 s π := by
  refine ⟨spider4_isTree, fun x y => (score4 x y : ℝ), fun x y => ?_,
    fun π h => spider4_unstable_int π fun u v hb => h u v ?_⟩
  · show ((score4 x y : ℤ) : ℝ) = -1 ∨ ((score4 x y : ℤ) : ℝ) = 0 ∨ ((score4 x y : ℤ) : ℝ) = 1
    rcases score4_values x y with h | h | h <;> rw [h] <;> norm_num
  · rw [blocks_iff] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · have := hb.2.1; simp only [others] at this ⊢; exact_mod_cast this
    · have := hb.2.2; simp only [others] at this ⊢; exact_mod_cast this

end spiderSigned

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.spider4_isTree
#print axioms UE05Followup.spider4_maxDegree
#print axioms UE05Followup.all_block4
#print axioms UE05Followup.spider_2211_unstable
