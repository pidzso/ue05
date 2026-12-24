import Mathlib

/-!
Stable assignments from a set of agents without directed cycle, and large sets without directed
cycle in sparse digraphs.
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

/-! ### Sets without directed cycle -/

/-- The digraph `r`, restricted to the members of `S`, has no directed cycle. -/
def AcyclicOn {A : Type*} (r : A → A → Prop) (S : Finset A) : Prop :=
  ∀ x, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) x x

theorem acyclicOn_insert {A : Type*} [DecidableEq A] {r : A → A → Prop} (hr : ∀ x, ¬ r x x)
    {S : Finset A} (hS : AcyclicOn r S) {v : A} (hv : ∀ a ∈ S, ¬ r a v) :
    AcyclicOn r (insert v S) := by
  have target : ∀ a b, Relation.TransGen
      (fun a b => a ∈ insert v S ∧ b ∈ insert v S ∧ r a b) a b → b ≠ v := by
    intro a b h
    have last : ∀ c, (c ∈ insert v S ∧ b ∈ insert v S ∧ r c b) → b ≠ v := by
      rintro c ⟨hc, -, hcb⟩ rfl
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hr _ hcb
      · exact hv c hc hcb
    cases h with
    | single h => exact last _ h
    | tail _ h => exact last _ h
  have lift : ∀ a b, a ≠ v → Relation.TransGen
      (fun a b => a ∈ insert v S ∧ b ∈ insert v S ∧ r a b) a b →
      Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) a b := by
    intro a b ha h
    induction h with
    | single h =>
      exact .single ⟨Finset.mem_of_mem_insert_of_ne h.1 ha,
        Finset.mem_of_mem_insert_of_ne h.2.1 (target _ _ (.single h)), h.2.2⟩
    | tail h h' ih =>
      exact ih.tail ⟨Finset.mem_of_mem_insert_of_ne h'.1 (target _ _ h),
        Finset.mem_of_mem_insert_of_ne h'.2.1 (target _ _ (h.tail h')), h'.2.2⟩
  intro x h
  exact hS x (lift x x (target _ _ h) h)

theorem acyclicOn_empty {A : Type*} (r : A → A → Prop) : AcyclicOn r ∅ := by
  intro x h
  cases h with
  | single h => simp at h
  | tail _ h => simp at h

theorem exists_coloring {A : Type*} [Fintype A] [DecidableEq A] (r : A → A → Prop)
    [DecidableRel r] (hr : ∀ x, ¬ r x x) (k : ℕ) (hk : ∀ x, #{y | r x y} < k) (M : Finset A) :
    ∃ c : A → Fin k, ∀ i, AcyclicOn r {x ∈ M | c x = i} := by
  induction M using Finset.strongInduction with
  | H M ih =>
    rcases M.eq_empty_or_nonempty with rfl | hM
    · obtain hA | ⟨⟨a⟩⟩ := isEmpty_or_nonempty A
      · exact ⟨fun x => hA.elim x, fun i => by simpa using acyclicOn_empty r⟩
      · exact ⟨fun _ => ⟨0, (Nat.zero_le _).trans_lt (hk a)⟩, fun i => by
          simpa using acyclicOn_empty r⟩
    · -- some member of `M` has fewer than `k` in-neighbours in `M`
      obtain ⟨v, hvM, hv⟩ : ∃ v ∈ M, #{x ∈ M | r x v} < k := by
        by_contra! hcon
        have h1 : #M * k ≤ ∑ v ∈ M, #{x ∈ M | r x v} := by
          simpa using Finset.card_nsmul_le_sum M _ k hcon
        have h2 : ∑ v ∈ M, #{x ∈ M | r x v} = ∑ x ∈ M, #{v ∈ M | r x v} :=
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
        have h3 : ∑ x ∈ M, #{v ∈ M | r x v} < ∑ _x ∈ M, k :=
          Finset.sum_lt_sum_of_nonempty hM fun x _ =>
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ M))).trans_lt
              (hk x)
        simp only [Finset.sum_const, smul_eq_mul] at h3
        omega
      obtain ⟨c, hc⟩ := ih (M.erase v) (Finset.erase_ssubset hvM)
      obtain ⟨i, hi⟩ : ∃ i : Fin k, i ∉ ({x ∈ M | r x v} : Finset A).image c := by
        by_contra! hcon
        have : (Finset.univ : Finset (Fin k)) ⊆ ({x ∈ M | r x v} : Finset A).image c :=
          fun i _ => hcon i
        have := (Finset.card_le_card this).trans Finset.card_image_le
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      refine ⟨Function.update c v i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        have : ({x ∈ M | Function.update c v j x = j} : Finset A)
            = insert v {x ∈ M.erase v | c x = j} := by
          ext x
          by_cases hx : x = v
          · subst hx; simp [hvM]
          · simp [hx]
        rw [this]
        refine acyclicOn_insert hr (hc j) fun a ha hav => hi ?_
        simp only [Finset.mem_filter, Finset.mem_erase] at ha
        exact Finset.mem_image.2 ⟨a, by simp [ha.1.2, hav], ha.2⟩
      · have : ({x ∈ M | Function.update c v i x = j} : Finset A)
            = {x ∈ M.erase v | c x = j} := by
          ext x
          by_cases hx : x = v
          · subst hx; simp [Ne.symm hj]
          · simp [hx]
        rw [this]
        exact hc j

/-- A digraph without loops on `m` vertices in which every outdegree is at most `k - 1` has a set
of at least `m / k` vertices that contains no directed cycle. -/
theorem sparse_acyclic_subset {A : Type*} [Fintype A] (r : A → A → Prop) [DecidableRel r]
    (hr : ∀ x, ¬ r x x) (k : ℕ) (hk : ∀ x, #{y | r x y} ≤ k - 1) (hk0 : 1 ≤ k) :
    ∃ S : Finset A, AcyclicOn r S ∧ (Fintype.card A : ℚ) / k ≤ #S := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring r hr k (fun x => by have := hk x; omega) Finset.univ
  have hsum : Fintype.card A = ∑ i : Fin k, #{x | c x = i} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ _
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i => #{x | c x = i}) Finset.univ_nonempty
  refine ⟨_, hc i, ?_⟩
  have h : Fintype.card A ≤ k * #{x | c x = i} := by
    rw [hsum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => hi j (Finset.mem_univ j)
  rw [div_le_iff₀ (by exact_mod_cast hk0), mul_comm]
  exact_mod_cast h

/-! ### Stable assignments -/

section stable

variable {V A R : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The friendship digraph of a score function: `y` is a friend of `x` if the score of `x` for `y`
is not zero. For scores 0 and 1 this says that the score is 1. -/
def Friend (s : A → A → R) (x y : A) : Prop := x ≠ y ∧ s x y ≠ 0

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

/-- Any graph, scores `≥ 0`: if a set `S` of agents, at least as many as there are seats of degree
at least 2, induces a friendship digraph without directed cycle, a stable assignment exists. -/
theorem stable_of_acyclic_set_nonneg [Fintype A] (hcard : Fintype.card V = Fintype.card A)
    (s : A → A → R) (hs : ∀ x y, 0 ≤ s x y) (S : Finset A) (hS : AcyclicOn (Friend s) S)
    (hSc : #{v | 2 ≤ G.degree v} ≤ #S) : ∃ π : V ≃ A, Stable G s π := by
  classical
  -- a linear order of the agents in which friends inside `S` come first
  let q : A → A → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ Friend s a b
  have hpo : IsPartialOrder A (fun b a => Relation.ReflTransGen q a b) :=
    { refl := fun a => .refl
      trans := fun a b c h1 h2 => h2.trans h1
      antisymm := fun a b h1 h2 => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h | h
        · exact h
        · exact (hS _ (Relation.TransGen.trans_left h h2)).elim }
  obtain ⟨t, ht, hqt⟩ := @extend_partialOrder A _ hpo
  let _ : LinearOrder A :=
    { le := t
      le_refl := ht.refl
      le_trans := ht.trans
      le_antisymm := ht.antisymm
      le_total := ht.total
      toDecidableLE := Classical.decRel _ }
  have hfirst : ∀ a ∈ S, ∀ b ∈ S, a < b → s a b = 0 := by
    intro a ha b hb hab
    by_contra h
    exact absurd (hqt b a (.single ⟨ha, hb, hab.ne, h⟩)) (not_le.2 hab)
  -- an assignment with all agents outside `S` on seats of degree at most 1
  obtain ⟨π₀, hπ₀⟩ : ∃ π : V ≃ A, ∀ v, 2 ≤ G.degree v → π v ∈ S := by
    obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq hSc
    let e : {v // v ∈ ({v | 2 ≤ G.degree v} : Finset V)} ≃ {a // a ∈ S'} :=
      Finset.equivOfCardEq hc.symm
    let e0 : V ≃ A := Fintype.equivOfCardEq hcard
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hcard
      (s := ({v | 2 ≤ G.degree v} : Finset V))
      (f := fun v => if h : v ∈ ({v | 2 ≤ G.degree v} : Finset V) then (e ⟨v, h⟩ : A) else e0 v)
      (Finset.subset_univ _) (by
        intro x hx y hy hxy
        have hx' := Finset.mem_coe.1 hx
        have hy' := Finset.mem_coe.1 hy
        simp only [dite_eq_left hx', dite_eq_left hy'] at hxy
        exact congrArg Subtype.val (e.injective (Subtype.ext hxy)))
    refine ⟨g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun v hv => ?_⟩
    have hv' : v ∈ ({v | 2 ≤ G.degree v} : Finset V) := by simpa using hv
    show (g v : A) ∈ S
    rw [hg v hv', dite_eq_left hv']
    exact hS' (e ⟨v, hv'⟩).2
  -- the lexicographically largest vector of utilities of the members of `S`
  let f : (V ≃ A) → Lex (A → R) := fun π => toLex fun a => if a ∈ S then utility G s π a else 0
  obtain ⟨π, hπ, hmax⟩ := Finset.exists_max_image
    ({π | ∀ v, 2 ≤ G.degree v → π v ∈ S} : Finset (V ≃ A)) f ⟨π₀, by simpa using hπ₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ hmax
  have key : ∀ u v, π u < π v → ¬ Blocks G s π u v := by
    intro u v huv hb
    have hu : 2 ≤ G.degree u := by
      by_contra h
      exact not_blocks_of_degree_le_one hs π (by omega) hb
    have hv : 2 ≤ G.degree v := by
      by_contra h
      exact not_blocks_of_degree_le_one hs π (by omega) ((blocks_comm s π u v).1 hb)
    have hle := hmax (exchange π u v) fun w hw => by
      by_cases h1 : w = u
      · subst h1; simpa using hπ v hv
      by_cases h2 : w = v
      · subst h2; simpa using hπ u hu
      rw [exchange_apply_of_ne π h1 h2]; exact hπ w hw
    refine absurd hle (not_le.2 ⟨π u, fun c hc => ?_, ?_⟩)
    · show (if c ∈ S then _ else _) = (if c ∈ S then _ else _)
      split_ifs with hcS
      · have hcu : π.symm c ≠ u := by
          intro h; rw [← h] at hc; simp at hc
        have hcv : π.symm c ≠ v := by
          intro h; rw [← h] at huv; simp only [Equiv.apply_symm_apply] at huv
          exact absurd (hc.trans huv) (lt_irrefl _)
        have hseat : (exchange π u v).symm c = π.symm c := by
          rw [Equiv.symm_apply_eq, exchange_apply_of_ne π hcu hcv, Equiv.apply_symm_apply]
        unfold utility
        rw [hseat]
        refine Finset.sum_congr rfl fun w _ => ?_
        have z1 : s c (π u) = 0 := hfirst c hcS _ (hπ u hu) hc
        have z2 : s c (π v) = 0 := hfirst c hcS _ (hπ v hv) (hc.trans huv)
        by_cases h1 : w = u
        · subst h1; rw [exchange_left, z1, z2]
        by_cases h2 : w = v
        · subst h2; rw [exchange_right, z1, z2]
        rw [exchange_apply_of_ne π h1 h2]
      · rfl
    · show (if π u ∈ S then _ else _) < (if π u ∈ S then _ else _)
      rw [ite_eq_left (hπ u hu), ite_eq_left (hπ u hu)]
      exact hb.2.1
  refine ⟨π, fun u v hb => ?_⟩
  rcases lt_trichotomy (π u) (π v) with h | h | h
  · exact key u v h hb
  · exact hb.1.ne (π.injective h)
  · exact key v u h ((blocks_comm s π u v).1 hb)

/-- Any graph, scores 0 and 1: if a set `S` of agents, at least as many as there are seats of
degree at least 2, induces a friendship digraph without directed cycle, a stable assignment
exists. -/
theorem stable_of_acyclic_set [Fintype A] (hcard : Fintype.card V = Fintype.card A)
    (s : A → A → ℝ) (hs : ∀ x y, s x y = 0 ∨ s x y = 1) (S : Finset A)
    (hS : AcyclicOn (fun x y => x ≠ y ∧ s x y = 1) S)
    (hSc : #{v | 2 ≤ G.degree v} ≤ #S) : ∃ π : V ≃ A, Stable G s π := by
  refine stable_of_acyclic_set_nonneg hcard s (fun x y => ?_) S ?_ hSc
  · rcases hs x y with h | h <;> simp [h]
  · have : (Friend s) = fun x y => x ≠ y ∧ s x y = 1 := by
      funext x y
      rcases hs x y with h | h <;> simp [Friend, h]
    rw [this]; exact hS

end stable

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.sparse_acyclic_subset
#print axioms UE05Followup.stable_of_acyclic_set_nonneg
#print axioms UE05Followup.stable_of_acyclic_set
