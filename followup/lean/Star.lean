import Mathlib

/-!
A star with at least three seats has a profile with scores -1, 0, 1 and no stable assignment.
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

section star

/-- The agents are the residues modulo `n`; `x` likes `x + 1` and dislikes `x - 1`. -/
def pursuit (n : ℕ) (x y : ZMod n) : ℝ := if y = x + 1 then 1 else if y = x - 1 then -1 else 0

theorem pursuit_facts {n : ℕ} (hn : 3 ≤ n) [NeZero n] (x : ZMod n) :
    pursuit n x x = 0 ∧ pursuit n x (x + 1) = 1 ∧ pursuit n (x + 1) x = -1 ∧ x + 1 ≠ x ∧
      ∑ y, pursuit n x y = 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hne : x + 1 ≠ x - 1 := by
    intro h; apply h2; linear_combination h
  refine ⟨?_, by simp [pursuit], ?_, by simpa using h1, ?_⟩
  · have a : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
    have b : x ≠ x - 1 := by
      intro h; apply h1; linear_combination h
    simp only [pursuit, ite_eq_right a, ite_eq_right b]
  · have a : x ≠ x + 1 + 1 := by
      intro h; apply h2; linear_combination -h
    simp only [pursuit, ite_eq_right a, add_sub_cancel_right, ite_true]
  · have : ∀ y, pursuit n x y = (if y = x + 1 then 1 else 0) + (if y = x - 1 then -1 else 0) := by
      intro y
      unfold pursuit
      by_cases h : y = x + 1
      · subst h; simp [hne]
      · simp [h]
    simp [this, Finset.sum_add_distrib]

/-- For every `n ≥ 3` there is a profile of `n` agents with scores in `{-1, 0, 1}` that has no
stable assignment on the star with `n` seats (`c` is the centre). -/
theorem star_unstable_profile (n : ℕ) (hn : 3 ≤ n) :
    ∃ s : Fin n → Fin n → ℝ, (∀ x y, s x y = -1 ∨ s x y = 0 ∨ s x y = 1) ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (c : V) (π : V ≃ Fin n),
        ¬ Stable (SimpleGraph.starGraph c) s π := by
  have : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  refine ⟨fun x y => pursuit n (e x) (e y), fun x y => ?_, fun V _ _ c π hst => ?_⟩
  · show pursuit n (e x) (e y) = _ ∨ pursuit n (e x) (e y) = _ ∨ pursuit n (e x) (e y) = _
    unfold pursuit; split_ifs <;> simp
  obtain ⟨h0, h1, h2, hne, hsum⟩ := pursuit_facts hn (e (π c))
  obtain ⟨hy0, -, -, -, hysum⟩ := pursuit_facts hn (e (π c) + 1)
  -- the seat of the agent that the agent in the centre likes
  let v : V := π.symm (e.symm (e (π c) + 1))
  have hv : e (π v) = e (π c) + 1 := by simp [v]
  have hvc : v ≠ c := by
    intro h; rw [h] at hv; exact hne hv.symm
  have hadj : (SimpleGraph.starGraph c).Adj c v := SimpleGraph.starGraph_center_adj hvc.symm
  have hleaf : ((SimpleGraph.starGraph c).neighborFinset v).erase c = ∅ := by
    ext w
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
      Finset.notMem_empty, iff_false]
    tauto
  have hcentre : ((SimpleGraph.starGraph c).neighborFinset c).erase v
      = (Finset.univ.erase c).erase v := by
    ext w
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
      Finset.mem_univ, and_true]
    constructor
    · exact fun h => ⟨h.1, h.2.1.symm⟩
    · exact fun h => ⟨h.1, h.2.symm, by simp⟩
  have htotal : ∀ x : ZMod n, ∑ w ∈ (Finset.univ.erase c).erase v, pursuit n x (e (π w))
      = ∑ y, pursuit n x y - pursuit n x (e (π c)) - pursuit n x (e (π v)) := by
    intro x
    rw [← Equiv.sum_comp (π.trans e) (pursuit n x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase (Finset.univ.erase c) _ (Finset.mem_erase.2 ⟨hvc, Finset.mem_univ v⟩)]
    simp only [Equiv.trans_apply]
    ring
  refine hst c v ((blocks_iff _ π c v).2 ⟨hadj, ?_, ?_⟩)
  · simp only [others, hleaf, hcentre, Finset.sum_empty]
    rw [htotal, hsum, h0, hv, h1]
    norm_num
  · simp only [others, hleaf, hcentre, Finset.sum_empty]
    rw [hv, htotal, hysum, h2, hv, hy0]
    norm_num

end star

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.star_unstable_profile
