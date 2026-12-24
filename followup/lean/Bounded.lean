import Mathlib

/-!
Trees with scores between 0 and 1: an assignment in which the two gains on an edge add up to at
most 3.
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

section bounded

variable {V A R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The gain of the agent on `u` when it changes places with the agent on `v`. -/
def gain (G : SimpleGraph V) [DecidableRel G.Adj] (s : A → A → R) (π : V ≃ A) (u v : V) : R :=
  utility G s (exchange π u v) (π u) - utility G s π (π u)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem gain_eq (s : A → A → R) (π : V ≃ A) {u v : V} (h : G.Adj u v) :
    gain G s π u v = others G s π (π u) v u - others G s π (π u) u v := by
  rw [gain, utility_before s π h, utility_after s π h]; ring

theorem blocks_iff_gain (s : A → A → R) (π : V ≃ A) (u v : V) :
    Blocks G s π u v ↔ G.Adj u v ∧ 0 < gain G s π u v ∧ 0 < gain G s π v u := by
  simp only [Blocks, gain, sub_pos, exchange_comm π v u]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The parent function of a tree with a root `r`; the level is the distance from `r`. -/
theorem exists_parent (hG : G.IsTree) (r : V) : ∃ par : V → V,
    (∀ v, v ≠ r → G.Adj v (par v) ∧ G.dist r v = G.dist r (par v) + 1) ∧
      ∀ u v, G.Adj u v → G.dist r v = G.dist r u + 1 → par v = u := by
  classical
  have hex : ∀ v, v ≠ r → ∃ u, G.Adj v u ∧ G.dist r v = G.dist r u + 1 := by
    intro v hv
    obtain ⟨p, hp⟩ := (hG.connected r v).exists_walk_length_eq_dist
    have hnil : ¬ p.Nil := fun h => hv h.eq.symm
    have hadj : G.Adj v p.penultimate := (p.adj_penultimate hnil).symm
    refine ⟨_, hadj, ?_⟩
    have h1 : G.dist r p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le _
    have h2 : p.dropLast.length + 1 = p.length := p.length_dropLast_add_one hnil
    rcases hG.dist_eq_dist_add_one_of_adj r hadj with h | h <;> omega
  have huniq : ∀ v u u', G.Adj v u → G.dist r v = G.dist r u + 1 → G.Adj v u' →
      G.dist r v = G.dist r u' + 1 → u = u' := by
    intro v u u' h1 h2 h3 h4
    obtain ⟨p, hp⟩ := (hG.connected r u).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := (hG.connected r u').exists_walk_length_eq_dist
    have hp' : (p.concat h1.symm).IsPath :=
      SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat]; omega)
    have hq' : (q.concat h3.symm).IsPath :=
      SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat]; omega)
    have := congrArg SimpleGraph.Walk.penultimate
      (congrArg Subtype.val ((hG.isAcyclic.subsingleton_path r v).elim ⟨_, hp'⟩ ⟨_, hq'⟩))
    simpa using this
  choose! par hpar using hex
  refine ⟨par, hpar, fun u v h hd => ?_⟩
  have hv : v ≠ r := by rintro rfl; simp at hd
  exact huniq v _ _ (hpar v hv).1 (hpar v hv).2 h.symm hd

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The change of the sum of the scores of all seats' agents for the agents on their children. -/
theorem change_eq (hG : G.IsTree) (r : V) (par : V → V)
    (hp1 : ∀ v, v ≠ r → G.Adj v (par v) ∧ G.dist r v = G.dist r (par v) + 1)
    (hp2 : ∀ u v, G.Adj u v → G.dist r v = G.dist r u + 1 → par v = u)
    (s : A → A → R) (π : V ≃ A) {u v : V} (hadj : G.Adj u v) (hd : G.dist r v = G.dist r u + 1) :
    ∑ w ∈ univ.erase r, s (exchange π u v (par w)) (exchange π u v w)
      - ∑ w ∈ univ.erase r, s (π (par w)) (π w)
      = gain G s π u v + gain G s π v u + (s (π v) (π u) - s (π u) (π v))
        + (if u = r then 0 else s (π (par u)) (π v) - s (π (par u)) (π u)
            + s (π u) (π (par u)) - s (π v) (π (par u))) := by
  have hvr : v ≠ r := by rintro rfl; simp at hd
  have hpv : par v = u := hp2 u v hadj hd
  have huv : u ≠ v := hadj.ne
  -- the neighbours of `v` other than `u` are its children
  have hN : ∀ a b : V, G.Adj a b → (par b = a ∧ b ≠ r) ∨ (par a = b ∧ a ≠ r) := by
    intro a b h
    rcases hG.dist_eq_dist_add_one_of_adj r h with h' | h'
    · exact Or.inr ⟨hp2 b a h.symm h', by rintro rfl; simp at h'⟩
    · exact Or.inl ⟨hp2 a b h h', by rintro rfl; simp at h'⟩
  have hNv : (G.neighborFinset v).erase u = {w ∈ univ.erase r | par w = v} := by
    ext w
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hN v w h2 with h | h
      · exact ⟨h.2, h.1⟩
      · exact absurd (h.1.symm.trans hpv) h1
    · rintro ⟨h1, h2⟩
      have h3 := hp1 w h1
      rw [h2] at h3
      exact ⟨by rintro rfl; omega, h3.1.symm⟩
  have hNu : ∀ f : V → R, ∑ w ∈ (G.neighborFinset u).erase v, f w
      = ∑ w ∈ univ.erase r with par w = u ∧ w ≠ v, f w + if u = r then 0 else f (par u) := by
    intro f
    have hset : (G.neighborFinset u).erase v
        = {w ∈ univ.erase r | par w = u ∧ w ≠ v} ∪ if u = r then ∅ else {par u} := by
      ext w
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, and_true, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hN u w h2 with h | h
        · exact Or.inl ⟨h.2, h.1, h1⟩
        · right; rw [ite_eq_right h.2]; simp [h.1]
      · rintro (⟨h1, h2, h3⟩ | h)
        · have := hp1 w h1
          rw [h2] at this
          exact ⟨h3, this.1.symm⟩
        · split_ifs at h with hur
          · simp at h
          · rw [Finset.mem_singleton] at h
            subst h
            have := hp1 u hur
            exact ⟨by rintro h; rw [h] at this; omega, this.1⟩
    rw [hset, Finset.sum_union]
    · split_ifs <;> simp
    · split_ifs with hur
      · simp
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        rintro ⟨h1, h2, -⟩
        have h3 := hp1 _ h1
        have h4 := hp1 u hur
        rw [h2] at h3
        omega
  -- the change, seat by seat
  have hpoint : ∀ w ∈ univ.erase r, s (exchange π u v (par w)) (exchange π u v w)
        - s (π (par w)) (π w)
      = (if w = v then s (π v) (π u) - s (π u) (π v) else 0)
        + (if w = u then s (π (par u)) (π v) - s (π (par u)) (π u) else 0)
        + (if par w = u ∧ w ≠ v then s (π v) (π w) - s (π u) (π w) else 0)
        + (if par w = v then s (π u) (π w) - s (π v) (π w) else 0) := by
    intro w hw
    have hwr : w ≠ r := by simpa using hw
    have hw1 := hp1 w hwr
    by_cases h1 : w = v
    · subst h1
      simp [hpv, huv, huv.symm]
    by_cases h2 : w = u
    · subst h2
      have a1 : par w ≠ w := fun h => by rw [h] at hw1; omega
      have a2 : par w ≠ v := fun h => by rw [h] at hw1; omega
      simp [h1, a1, a2, exchange_apply_of_ne π a1 a2]
    by_cases h3 : par w = u
    · simp [h1, h2, h3, huv, exchange_apply_of_ne π h2 h1]
    by_cases h4 : par w = v
    · simp [h1, h2, h4, huv.symm, exchange_apply_of_ne π h2 h1]
    · simp [h1, h2, h3, h4, exchange_apply_of_ne π h2 h1, exchange_apply_of_ne π h3 h4]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
  rw [gain_eq s π hadj, gain_eq s π hadj.symm]
  simp only [others, hNv, hNu, Finset.sum_sub_distrib]
  have mv : v ∈ univ.erase r := by simp [hvr]
  by_cases hur : u = r
  · have mu : u ∉ univ.erase r := by simp [hur]
    simp only [ite_eq_left mv, ite_eq_right mu, ite_eq_left hur]; ring
  · have mu : u ∈ univ.erase r := by simp [hur]
    simp only [ite_eq_left mv, ite_eq_left mu, ite_eq_right hur]; ring

/-- Every tree, scores between 0 and 1: there is an assignment in which the gains of the two agents
on an edge add up to at most 3. In particular no two neighbours have gains, both positive, of sum
greater than 3. -/
theorem bounded_gain_assignment [Fintype A] (hG : G.IsTree)
    (hcard : Fintype.card V = Fintype.card A) (s : A → A → R)
    (hs : ∀ x y, 0 ≤ s x y ∧ s x y ≤ 1) :
    ∃ π : V ≃ A, ∀ u v, G.Adj u v → gain G s π u v + gain G s π v u ≤ 3 := by
  have e₀ : V ≃ A := Fintype.equivOfCardEq hcard
  have : Finite (V ≃ A) := Finite.of_equiv _ ((Equiv.refl V).equivCongr e₀)
  have : Nonempty (V ≃ A) := ⟨e₀⟩
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨par, hp1, hp2⟩ := exists_parent hG r
  obtain ⟨π, hπ⟩ := Finite.exists_max
    (fun π : V ≃ A => ∑ w ∈ univ.erase r, s (π (par w)) (π w))
  have key : ∀ u v, G.Adj u v → G.dist r v = G.dist r u + 1 →
      gain G s π u v + gain G s π v u ≤ 3 := by
    intro u v hadj hd
    have h1 := change_eq hG r par hp1 hp2 s π hadj hd
    have h2 := hπ (exchange π u v)
    have b1 := hs (π v) (π u)
    have b2 := hs (π u) (π v)
    split_ifs at h1
    · linarith
    · have b3 := hs (π (par u)) (π v)
      have b4 := hs (π (par u)) (π u)
      have b5 := hs (π u) (π (par u))
      have b6 := hs (π v) (π (par u))
      linarith
  refine ⟨π, fun u v hadj => ?_⟩
  rcases hG.dist_eq_dist_add_one_of_adj r hadj with h | h
  · rw [add_comm]; exact key v u hadj.symm h
  · exact key u v hadj h

/-- Every tree, scores 0 and 1: there is an assignment in which in every blocking pair one of the
two agents gains exactly 1. -/
theorem bounded_gain_assignment_binary [Fintype A] (hG : G.IsTree)
    (hcard : Fintype.card V = Fintype.card A) (s : A → A → ℝ)
    (hs : ∀ x y, s x y = 0 ∨ s x y = 1) :
    ∃ π : V ≃ A, ∀ u v, Blocks G s π u v → gain G s π u v = 1 ∨ gain G s π v u = 1 := by
  obtain ⟨π, hπ⟩ := bounded_gain_assignment hG hcard s
    (fun x y => by rcases hs x y with h | h <;> simp [h])
  have hint : ∀ u v, ∃ k : ℤ, gain G s π u v = k := by
    have h1 : ∀ x y, ∃ k : ℤ, s x y = k := fun x y => by
      rcases hs x y with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    choose t ht using h1
    intro u v
    exact ⟨utility G t (exchange π u v) (π u) - utility G t π (π u), by simp [gain, utility, ht]⟩
  refine ⟨π, fun u v hb => ?_⟩
  obtain ⟨hadj, h1, h2⟩ := (blocks_iff_gain s π u v).1 hb
  have h3 := hπ u v hadj
  obtain ⟨a, ha⟩ := hint u v
  obtain ⟨b, hb⟩ := hint v u
  rw [ha, hb] at h3 ⊢
  rw [ha] at h1
  rw [hb] at h2
  norm_cast at *
  omega

end bounded

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.bounded_gain_assignment
#print axioms UE05Followup.bounded_gain_assignment_binary
#print axioms UE05Followup.exists_parent
#print axioms UE05Followup.blocks_iff_gain
