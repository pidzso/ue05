import Mathlib

/-!
Stable assignments on trees that are filled from a root: every agent has at most one friend,
decreasing degrees, and a seat with many leaves that separates the tree.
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

section greedy

variable {V A R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- With scores `≥ 0` an edge at a seat of degree at most 1 does not block. -/
theorem not_blocks_of_degree_le_one {s : A → A → R} (hs : ∀ x y, 0 ≤ s x y) (π : V ≃ A) {u v : V}
    (hu : G.degree u ≤ 1) : ¬ Blocks G s π u v := by
  rw [blocks_iff]
  rintro ⟨h, -, h2⟩
  have : (G.neighborFinset u).erase v = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (by simpa using h),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  rw [others, others, this, Finset.sum_empty] at h2
  exact absurd h2 (not_lt.2 (Finset.sum_nonneg fun _ _ => hs _ _))

/-- Lemma 2.1 of the paper: with scores `≥ 0` an edge at a leaf (a seat of degree one) never
blocks. -/
theorem leaf_edge_not_blocks {s : A → A → R} (hs : ∀ x y, 0 ≤ s x y) (π : V ≃ A) {u v : V}
    (h : G.degree u = 1 ∨ G.degree v = 1) : ¬ Blocks G s π u v := by
  rcases h with h | h
  · exact not_blocks_of_degree_le_one hs π h.le
  · exact fun hb => not_blocks_of_degree_le_one hs π h.le ((blocks_comm s π u v).1 hb)

/-- Few small terms against many large ones. -/
theorem sum_le_sum_of_card_le {ι : Type*} {f g : ι → R} {B C : Finset ι} (hBC : #B ≤ #C)
    (h : ∀ b ∈ B, ∀ c ∈ C, f b ≤ g c) (hg : ∀ c ∈ C, 0 ≤ g c) : ∑ b ∈ B, f b ≤ ∑ c ∈ C, g c := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa using Finset.sum_nonneg hg
  · have hC : C.Nonempty := Finset.card_pos.1 ((Finset.card_pos.2 hB).trans_le hBC)
    obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image C g hC
    calc ∑ b ∈ B, f b ≤ #B • g c₀ := Finset.sum_le_card_nsmul _ _ _ fun b hb => h b hb c₀ hc₀
      _ ≤ #C • g c₀ := nsmul_le_nsmul_left (hg c₀ hc₀) hBC
      _ ≤ ∑ c ∈ C, g c := Finset.card_nsmul_le_sum _ _ _ hmin

omit [IsOrderedAddMonoid R] [Fintype V] in
/-- Filling from a root `r`, level by level: the agent on the parent of `v` gives the agent on `v`
at least the score of every agent on a deeper level. The agent `a` of the root is free. -/
theorem exists_greedy [Finite V] (e₀ : V ≃ A) (s : A → A → R) (r : V) (par : V → V) (d : V → ℕ)
    (hpar : ∀ v, v ≠ r → d (par v) < d v) (hroot : ∀ v, v ≠ r → d r < d v) (a : A) :
    ∃ π : V ≃ A, π r = a ∧
      ∀ v, v ≠ r → ∀ w, d v < d w → s (π (par v)) (π w) ≤ s (π (par v)) (π v) := by
  classical
  have : Finite (V ≃ A) := Finite.of_equiv _ ((Equiv.refl V).equivCongr e₀)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let _ : LinearOrder V := LinearOrder.lift' (fun v => toLex (d v, e v)) (by
    intro v w h
    exact e.injective (Prod.ext_iff.1 (toLex.injective h)).2)
  have hlt : ∀ v w : V, v < w → d v ≤ d w := by
    intro v w h
    have h' : toLex (d v, e v) < toLex (d w, e w) := h
    rcases Prod.Lex.toLex_lt_toLex.1 h' with h | h
    · exact h.le
    · exact h.1.le
  let f : (V ≃ A) → Lex (V → R) :=
    fun π => toLex fun v => if v = r then 0 else s (π (par v)) (π v)
  have hne : Nonempty {π : V ≃ A // π r = a} := ⟨⟨e₀.trans (Equiv.swap (e₀ r) a), by simp⟩⟩
  obtain ⟨⟨π, hπ⟩, hmax⟩ := Finite.exists_max (fun π : {π : V ≃ A // π r = a} => f π.1)
  refine ⟨π, hπ, fun v hv w hvw => ?_⟩
  by_contra hcon
  have hwr : w ≠ r := by
    rintro rfl
    exact absurd (hroot v hv) (not_lt.2 hvw.le)
  have h1 : ∀ x, d x < d v → exchange π v w x = π x := fun x hx =>
    exchange_apply_of_ne π (by rintro rfl; exact lt_irrefl _ hx)
      (by rintro rfl; exact absurd hvw (not_lt.2 hx.le))
  have hle := hmax ⟨exchange π v w, by rw [h1 r (hroot v hv), hπ]⟩
  refine absurd hle (not_le.2 ⟨v, fun x hx => ?_, ?_⟩)
  · show (if x = r then _ else _) = (if x = r then _ else _)
    split_ifs with hxr
    · rfl
    · have hd := hlt x v hx
      rw [h1 (par x) ((hpar x hxr).trans_le hd), exchange_apply_of_ne π hx.ne
        (by rintro rfl; exact absurd hvw (not_lt.2 hd))]
  · show (if v = r then _ else _) < (if v = r then _ else _)
    rw [ite_eq_right hv, ite_eq_right hv, h1 _ (hpar v hv), exchange_left]
    exact not_le.1 hcon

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

/-- If on every edge from a seat to a seat farther from `r` the agent on the nearer seat does not
gain, the assignment is stable. -/
theorem stable_of_content (hG : G.IsTree) (r : V) (s : A → A → R) (π : V ≃ A)
    (h : ∀ u v, G.Adj u v → G.dist r v = G.dist r u + 1 →
      others G s π (π u) v u ≤ others G s π (π u) u v) : Stable G s π := by
  intro u v hb
  obtain ⟨hadj, h1, h2⟩ := (blocks_iff s π u v).1 hb
  rcases hG.dist_eq_dist_add_one_of_adj r hadj with hd | hd
  · exact absurd h2 (not_lt.2 (h v u hadj.symm hd))
  · exact absurd h1 (not_lt.2 (h u v hadj hd))

/-- On a tree with scores `≥ 0` in which every agent has a positive score for at most one other
agent, a stable assignment exists. -/
theorem stable_of_one_positive_score (hG : G.IsTree) (e₀ : V ≃ A) (s : A → A → R)
    (hs : ∀ x y, 0 ≤ s x y)
    (hone : ∀ x y z, x ≠ y → x ≠ z → 0 < s x y → 0 < s x z → y = z) :
    ∃ π : V ≃ A, Stable G s π := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨par, hp1, hp2⟩ := exists_parent hG r
  obtain ⟨π, -, hπ⟩ := exists_greedy e₀ s r par (G.dist r)
    (fun v hv => by have := (hp1 v hv).2; omega)
    (fun v hv => by have := (hp1 v hv).2; rw [SimpleGraph.dist_self]; omega) (e₀ r)
  refine ⟨π, stable_of_content hG r s π fun u v hadj hd => ?_⟩
  have h0 : others G s π (π u) v u = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    by_contra hne
    have hpos : 0 < s (π u) (π w) := lt_of_le_of_ne (hs _ _) (Ne.symm hne)
    have hdw : G.dist r w = G.dist r v + 1 := by
      rcases hG.dist_eq_dist_add_one_of_adj r hw.2 with h | h
      · exact absurd ((hp2 w v hw.2.symm h).symm.trans (hp2 u v hadj hd)) hw.1
      · exact h
    have hv : v ≠ r := by rintro rfl; simp at hd
    have hle := hπ v hv w (by omega)
    rw [hp2 u v hadj hd] at hle
    have := hone (π u) (π v) (π w) (fun h => hadj.ne (π.injective h))
      (fun h => hw.1 (π.injective h).symm) (hpos.trans_le hle) hpos
    exact hw.2.ne (π.injective this)
  rw [h0]
  exact Finset.sum_nonneg fun _ _ => hs _ _

/-- Every tree, scores 0 and 1: if every agent has at most one friend, a stable assignment
exists. -/
theorem stable_of_outdegree_le_one [Fintype A] [DecidableEq A] (hG : G.IsTree)
    (hcard : Fintype.card V = Fintype.card A) (s : A → A → ℝ)
    (hs : ∀ x y, s x y = 0 ∨ s x y = 1) (hone : ∀ x, #{y | x ≠ y ∧ s x y = 1} ≤ 1) :
    ∃ π : V ≃ A, Stable G s π := by
  refine stable_of_one_positive_score hG (Fintype.equivOfCardEq hcard) s
    (fun x y => by rcases hs x y with h | h <;> simp [h]) fun x y z hy hz h1 h2 => ?_
  have hy' : s x y = 1 := (hs x y).resolve_left h1.ne'
  have hz' : s x z = 1 := (hs x z).resolve_left h2.ne'
  exact Finset.card_le_one.1 (hone x) y (by simp [hy, hy']) z (by simp [hz, hz'])

/-- A tree with a root `r` such that no neighbour of `r` has larger degree than `r`, and every
child `v` of another seat `u` has degree at most `deg u - 1` (`v` is a child of `u` if it is
adjacent to `u` and farther from `r`): for all scores `≥ 0` a stable assignment exists. -/
theorem stable_of_decreasing_degrees [Fintype A] (hG : G.IsTree)
    (hcard : Fintype.card V = Fintype.card A) (r : V)
    (hr : ∀ v, G.Adj r v → G.degree v ≤ G.degree r)
    (hdeg : ∀ u v, u ≠ r → G.Adj u v → G.dist r v = G.dist r u + 1 →
      G.degree v ≤ G.degree u - 1)
    (s : A → A → R) (hs : ∀ x y, 0 ≤ s x y) : ∃ π : V ≃ A, Stable G s π := by
  have e₀ : V ≃ A := Fintype.equivOfCardEq hcard
  obtain ⟨par, hp1, hp2⟩ := exists_parent hG r
  obtain ⟨π, -, hπ⟩ := exists_greedy e₀ s r par (G.dist r)
    (fun v hv => by have := (hp1 v hv).2; omega)
    (fun v hv => by have := (hp1 v hv).2; rw [SimpleGraph.dist_self]; omega) (e₀ r)
  refine ⟨π, stable_of_content hG r s π fun u v hadj hd => ?_⟩
  -- the children of `u` other than `v`
  have hsub : ({x ∈ (G.neighborFinset u).erase v | G.dist r x = G.dist r u + 1} : Finset V) ⊆
      (G.neighborFinset u).erase v := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hs _ _)
  refine sum_le_sum_of_card_le ?_ ?_ fun _ _ => hs _ _
  · have hv1 : #((G.neighborFinset v).erase u) = G.degree v - 1 := by
      rw [Finset.card_erase_of_mem (by simpa using hadj.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hu1 : #((G.neighborFinset u).erase v) = G.degree u - 1 := by
      rw [Finset.card_erase_of_mem (by simpa using hadj),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hv1]
    by_cases hur : u = r
    · subst hur
      rw [Finset.filter_true_of_mem, hu1]
      · exact Nat.sub_le_sub_right (hr v hadj) 1
      · intro x hx
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
        rcases hG.dist_eq_dist_add_one_of_adj u hx.2 with h | h
        · simp at h
        · exact h
    · have hsub2 : ((G.neighborFinset u).erase v).erase (par u) ⊆
          ({x ∈ (G.neighborFinset u).erase v | G.dist r x = G.dist r u + 1} : Finset V) := by
        intro x hx
        rw [Finset.mem_erase] at hx
        refine Finset.mem_filter.2 ⟨hx.2, ?_⟩
        have hx2 := hx.2
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx2
        rcases hG.dist_eq_dist_add_one_of_adj r hx2.2 with h | h
        · exact absurd (hp2 x u hx2.2.symm h).symm hx.1
        · exact h
      have h1 := Finset.card_le_card hsub2
      have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset u).erase v) (a := par u)
      have h3 := hdeg u v hur hadj hd
      omega
  · intro w hw x hx
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    have hdw : G.dist r w = G.dist r v + 1 := by
      rcases hG.dist_eq_dist_add_one_of_adj r hw.2 with h | h
      · exact absurd ((hp2 w v hw.2.symm h).symm.trans (hp2 u v hadj hd)) hw.1
      · exact h
    have hxr : x ≠ r := by rintro rfl; simp at hx
    have hle := hπ x hxr w (by omega)
    rwa [hp2 u x hx.1.2 hx.2] at hle

end greedy

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.stable_of_one_positive_score
#print axioms UE05Followup.stable_of_outdegree_le_one
#print axioms UE05Followup.stable_of_decreasing_degrees
#print axioms UE05Followup.exists_parent
#print axioms UE05Followup.exists_greedy
#print axioms UE05Followup.leaf_edge_not_blocks
