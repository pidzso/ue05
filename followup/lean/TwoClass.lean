import Mathlib

/-!
Two classes of agents: on every graph every sequence of blocking exchanges ends.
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

section twoClass

variable {V A R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem others_eq_sum [AddCommMonoid R] (s : A → A → R) (π : V ≃ A) (x : A) (v u : V) :
    others G s π x v u = ∑ w ∈ (univ.erase u).erase v, if G.Adj v w then s x (π w) else 0 := by
  rw [others, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
    and_true]
  exact ⟨fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

omit [DecidableRel G.Adj] in
/-- A sum over all ordered pairs, split at two members. -/
theorem sum_pairs_split [Ring R] (H : V → V → R) (hsymm : ∀ w z, H w z = H z w)
    (hdiag : ∀ w, H w w = 0) {u v : V} (huv : u ≠ v) :
    ∑ w, ∑ z, H w z = 2 * H u v + 2 * ∑ z ∈ (univ.erase u).erase v, H u z
      + 2 * ∑ z ∈ (univ.erase u).erase v, H v z
      + ∑ w ∈ (univ.erase u).erase v, ∑ z ∈ (univ.erase u).erase v, H w z := by
  have split : ∀ f : V → R, ∑ z, f z = f u + (f v + ∑ z ∈ (univ.erase u).erase v, f z) := by
    intro f
    rw [Finset.add_sum_erase _ f (by simp [huv.symm]), Finset.add_sum_erase _ f (Finset.mem_univ u)]
  rw [split]
  simp only [split (H _), Finset.sum_add_distrib, hdiag, hsymm v u]
  rw [Finset.sum_congr rfl fun w _ => hsymm w u, Finset.sum_congr rfl fun w _ => hsymm w v]
  noncomm_ring

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The weight of an adjacent pair of agents: `M 1 1` for two agents of class 1, `- M 1 2` for two
agents of class 2, zero for a mixed pair. -/
def weight (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R) (x y : A) : R :=
  if cl x = 0 ∧ cl y = 0 then M 0 0 else if cl x = 1 ∧ cl y = 1 then - M 0 1 else 0

/-- The potential: the sum of the weights over all ordered pairs of adjacent seats. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R)
    (π : V ≃ A) : R := ∑ w, ∑ z, if G.Adj w z then weight cl M (π w) (π z) else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem potential_exchange (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R) (s : A → A → R)
    (hs : ∀ x y, x ≠ y → s x y = M (cl x) (cl y)) (π : V ≃ A) {u v : V} (h : G.Adj u v)
    (hu : cl (π u) = 0) (hv : cl (π v) = 1) :
    potential G cl M (exchange π u v) - potential G cl M π
      = 2 * (others G s π (π u) v u - others G s π (π u) u v) := by
  have hsymm : ∀ x y, weight cl M x y = weight cl M y x := by
    intro x y; simp only [weight, and_comm]
  have hH : ∀ π : V ≃ A, ∀ w z, (if G.Adj w z then weight cl M (π w) (π z) else 0)
      = if G.Adj z w then weight cl M (π z) (π w) else 0 := by
    intro π w z; simp only [G.adj_comm w z, hsymm (π w) (π z)]
  have hd : ∀ π : V ≃ A, ∀ w, (if G.Adj w w then weight cl M (π w) (π w) else 0) = 0 := by
    intro π w; simp
  have hT : ∀ w ∈ (univ.erase u).erase v, exchange π u v w = π w := by
    intro w hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    exact exchange_apply_of_ne π hw.2 hw.1
  have hrest : ∑ w ∈ (univ.erase u).erase v, ∑ z ∈ (univ.erase u).erase v,
        (if G.Adj w z then weight cl M (exchange π u v w) (exchange π u v z) else 0)
      = ∑ w ∈ (univ.erase u).erase v, ∑ z ∈ (univ.erase u).erase v,
        (if G.Adj w z then weight cl M (π w) (π z) else 0) :=
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun z hz => by rw [hT w hw, hT z hz]
  have hrow : ∀ a b : V, ∑ z ∈ (univ.erase u).erase v,
        (if G.Adj a z then weight cl M (π b) (exchange π u v z) else 0)
      = ∑ z ∈ (univ.erase u).erase v, (if G.Adj a z then weight cl M (π b) (π z) else 0) :=
    fun a b => Finset.sum_congr rfl fun z hz => by rw [hT z hz]
  have hdiff : ∀ a : V, ∑ z ∈ (univ.erase u).erase v,
        (if G.Adj a z then weight cl M (π u) (π z) else 0)
      - ∑ z ∈ (univ.erase u).erase v, (if G.Adj a z then weight cl M (π v) (π z) else 0)
      = ∑ z ∈ (univ.erase u).erase v, (if G.Adj a z then s (π u) (π z) else 0) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z ≠ u := by simp only [Finset.mem_erase] at hz; exact hz.2.1
    split_ifs
    · rw [hs _ _ fun e => hz' (π.injective e).symm, hu]
      have : cl (π z) = 0 ∨ cl (π z) = 1 := by omega
      rcases this with hc | hc <;> simp [weight, hu, hv, hc]
    · simp
  unfold potential
  rw [sum_pairs_split _ (hH _) (hd _) h.ne, sum_pairs_split _ (hH _) (hd _) h.ne, hrest]
  simp only [exchange_left, exchange_right, hrow, hsymm (π v) (π u)]
  have hcomm : (univ.erase v).erase u = (univ.erase u).erase v := Finset.erase_right_comm
  rw [others_eq_sum, others_eq_sum, hcomm, ← hdiff v, ← hdiff u]
  ring

theorem potential_lt (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R) (s : A → A → R)
    (hs : ∀ x y, x ≠ y → s x y = M (cl x) (cl y)) (π : V ≃ A) {u v : V} (hb : Blocks G s π u v) :
    potential G cl M π < potential G cl M (exchange π u v) := by
  have key : ∀ u v, Blocks G s π u v → cl (π u) = 0 → cl (π v) = 1 →
      potential G cl M π < potential G cl M (exchange π u v) := by
    intro u v hb hu hv
    obtain ⟨hadj, h1, -⟩ := (blocks_iff s π u v).1 hb
    have := potential_exchange cl M s hs π hadj hu hv
    linarith
  have same : cl (π u) ≠ cl (π v) := by
    intro hc
    obtain ⟨hadj, h1, h2⟩ := (blocks_iff s π u v).1 hb
    have e : ∀ a b : V, (a = u ∧ b = v ∨ a = v ∧ b = u) →
        others G s π (π u) a b = others G s π (π v) a b := by
      intro a b hab
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      have hwu : w ≠ u ∧ w ≠ v := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hw.2.ne', hw.1⟩
        · exact ⟨hw.1, hw.2.ne'⟩
      rw [hs _ _ fun e => hwu.1 (π.injective e).symm, hs _ _ fun e => hwu.2 (π.injective e).symm,
        hc]
    rw [e u v (Or.inl ⟨rfl, rfl⟩), e v u (Or.inr ⟨rfl, rfl⟩)] at h1
    exact lt_asymm h1 h2
  have : cl (π u) = 0 ∧ cl (π v) = 1 ∨ cl (π v) = 0 ∧ cl (π u) = 1 := by omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key u v hb h1 h2
  · rw [exchange_comm]
    exact key v u ((blocks_comm s π u v).1 hb) h1 h2

/-- `Step G s π π'`: the assignment `π'` comes from `π` by one blocking exchange. -/
def Step (G : SimpleGraph V) [DecidableRel G.Adj] (s : A → A → R) (π π' : V ≃ A) : Prop :=
  ∃ u v, Blocks G s π u v ∧ π' = exchange π u v

/-- Two classes of agents, the score of `x` for `y` depends only on the classes of `x` and `y`: on
every graph there is no infinite sequence of blocking exchanges. -/
theorem two_class_swaps_end (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R) (s : A → A → R)
    (hs : ∀ x y, x ≠ y → s x y = M (cl x) (cl y)) :
    ¬ ∃ π : ℕ → (V ≃ A), ∀ i, Step G s (π i) (π (i + 1)) := by
  rintro ⟨π, hπ⟩
  have hmono : StrictMono fun i => potential G cl M (π i) := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨u, v, hb, he⟩ := hπ i
    rw [he]
    exact potential_lt cl M s hs (π i) hb
  have hinj : Function.Injective π := fun i j h => hmono.injective (by simp only [h])
  have : Finite (V ≃ A) := Finite.of_equiv _ ((Equiv.refl V).equivCongr (π 0))
  exact not_injective_infinite_finite π hinj

/-- Two classes of agents: a stable assignment exists on every graph. -/
theorem two_class_stable (e₀ : V ≃ A) (cl : A → Fin 2) (M : Fin 2 → Fin 2 → R) (s : A → A → R)
    (hs : ∀ x y, x ≠ y → s x y = M (cl x) (cl y)) : ∃ π : V ≃ A, Stable G s π := by
  have : Finite (V ≃ A) := Finite.of_equiv _ ((Equiv.refl V).equivCongr e₀)
  have : Nonempty (V ≃ A) := ⟨e₀⟩
  obtain ⟨π, hπ⟩ := Finite.exists_max (potential G cl M : (V ≃ A) → R)
  exact ⟨π, fun u v hb => absurd (hπ _) (not_le.2 (potential_lt cl M s hs π hb))⟩

end twoClass

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.two_class_swaps_end
#print axioms UE05Followup.two_class_stable
