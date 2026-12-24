import Mathlib

/-!
A seat with many leaves separates a tree: stable assignments of the pieces behind the seat give a
stable assignment of the tree.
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

section separating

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

/-- The piece behind the neighbour `x` of `r`: the seat `r` and all seats that can be reached from
`x` by a walk that avoids `r`. -/
def piece (G : SimpleGraph V) (r x : V) : Set V :=
  {v | v = r ∨ ∃ p : G.Walk x v, r ∉ p.support}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_symm {r x v : V} (h : ∃ p : G.Walk x v, r ∉ p.support) :
    ∃ p : G.Walk v x, r ∉ p.support := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_trans {r x v w : V} (h : ∃ p : G.Walk x v, r ∉ p.support)
    (h' : ∃ p : G.Walk v w, r ∉ p.support) : ∃ p : G.Walk x w, r ∉ p.support := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.mem_support_append_iff]; tauto⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_adj {r v w : V} (h : G.Adj v w) (hv : v ≠ r) (hw : w ≠ r) :
    ∃ p : G.Walk v w, r ∉ p.support :=
  ⟨h.toWalk, by simp [hv.symm, hw.symm]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_ne {r x v : V} (h : ∃ p : G.Walk x v, r ∉ p.support) : v ≠ r := by
  obtain ⟨p, hp⟩ := h
  rintro rfl
  exact hp p.end_mem_support

open Classical in
/-- Connected graphs, scores `≥ 0`. Suppose that at least `deg x - 1` leaves are adjacent to the
seat `r` for every neighbour `x` of `r` that is not a leaf, and that for every such `x`, every set
`B` of as many agents as the piece behind `x` has seats and every `b` in `B`, the piece has an
assignment of the agents of `B` that is stable and has `b` on `r`. Then the graph has a stable
assignment. -/
theorem stable_of_separating_seat_connected [Fintype A] (hG : G.Connected)
    (hcard : Fintype.card V = Fintype.card A) (s : A → A → R) (hs : ∀ x y, 0 ≤ s x y) (r : V)
    (hleaf : ∀ x, G.Adj r x → 2 ≤ G.degree x →
      G.degree x - 1 ≤ #{l | G.Adj r l ∧ G.degree l = 1})
    (hpiece : ∀ x, G.Adj r x → 2 ≤ G.degree x → ∀ B : Finset A,
      #B = Fintype.card (piece G r x) → ∀ b : B, ∃ σ : piece G r x ≃ B,
        σ ⟨r, Or.inl rfl⟩ = b ∧
          Stable (G.induce (piece G r x)) (fun a b : B => s a b) σ) :
    ∃ π : V ≃ A, Stable G s π := by
  have e₀ : V ≃ A := Fintype.equivOfCardEq hcard
  let D : Finset V := {l | G.Adj r l ∧ G.degree l = 1}
  have hD : ∀ l, l ∈ D ↔ G.Adj r l ∧ G.degree l = 1 := fun l => by simp [D]
  have hrD : r ∉ D := fun h => G.loopless.irrefl r ((hD r).1 h).1
  -- the only neighbour of a seat of `D` is `r`
  have hDn : ∀ l ∈ D, ∀ w, G.Adj l w → w = r := by
    intro l hl w hw
    obtain ⟨h1, h2⟩ := (hD l).1 hl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at h2
    obtain ⟨a, ha⟩ := h2
    have m1 : w ∈ G.neighborFinset l := by simpa using hw
    have m2 : r ∈ G.neighborFinset l := by simpa using h1.symm
    rw [ha, Finset.mem_singleton] at m1 m2
    rw [m1, m2]
  -- fill `r` and the leaves at `r`
  obtain ⟨π₀, -, hπ₀⟩ := exists_greedy e₀ s r (fun _ => r)
    (fun v => if v = r then 0 else if v ∈ D then 1 else 2)
    (fun v hv => by simp only [ite_true, ite_eq_right hv]; split_ifs <;> omega)
    (fun v hv => by simp only [ite_true, ite_eq_right hv]; split_ifs <;> omega) (e₀ r)
  have htop : ∀ l ∈ D, ∀ w, w ≠ r → w ∉ D → s (π₀ r) (π₀ w) ≤ s (π₀ r) (π₀ l) := by
    intro l hl w hw hwD
    have hlr : l ≠ r := by rintro rfl; exact hrD hl
    exact hπ₀ l hlr w (by simp [hlr, hl, hw, hwD])
  -- the seats outside `r` and `D` and the neighbour of `r` that represents their component
  have hin : ∀ x v, G.Adj r x → v ∉ D → (∃ p : G.Walk x v, r ∉ p.support) → 2 ≤ G.degree x := by
    rintro x v hx hv ⟨p, hp⟩
    have hpos : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨r, hx.symm⟩
    by_contra hlt
    have hxD : x ∈ D := (hD x).2 ⟨hx, by omega⟩
    cases p with
    | nil => exact hv hxD
    | cons h q =>
      have := hDn x hxD _ h
      subst this
      exact hp (by simp)
  have hout : ∀ x v, 2 ≤ G.degree x → (∃ p : G.Walk x v, r ∉ p.support) → v ∉ D := by
    intro x v hx h hv
    obtain ⟨p, hp⟩ := reach_symm h
    cases p with
    | nil => have := ((hD _).1 hv).2; omega
    | cons h q =>
      have := hDn _ hv _ h
      subst this
      exact hp (by simp)
  have hex : ∀ v, v ≠ r → ∃ x, G.Adj r x ∧ ∃ p : G.Walk x v, r ∉ p.support := by
    intro v hv
    obtain ⟨p, hp⟩ := (hG r v).exists_isPath
    cases p with
    | nil => exact absurd rfl hv
    | cons h q => exact ⟨_, h, q, ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2⟩
  let P : V → V → Prop := fun v x => G.Adj r x ∧ ∃ p : G.Walk x v, r ∉ p.support
  let rep : V → V := fun v => if h : ∃ x, P v x then h.choose else r
  have hrep : ∀ v, v ≠ r → P v (rep v) := by
    intro v hv
    have h : ∃ x, P v x := hex v hv
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  have hrepeq : ∀ v w, (∃ p : G.Walk v w, r ∉ p.support) → rep v = rep w := by
    intro v w h
    have : P v = P w := by
      funext x
      exact propext ⟨fun h' => ⟨h'.1, reach_trans h'.2 h⟩,
        fun h' => ⟨h'.1, reach_trans h'.2 (reach_symm h)⟩⟩
    simp only [rep, this]
  -- the stable assignments of the pieces, as functions on all seats
  have hτ : ∀ x, ∃ τ : V → A, G.Adj r x → 2 ≤ G.degree x →
      τ r = π₀ r ∧ (∀ v ∈ piece G r x, ∃ w ∈ piece G r x, τ v = π₀ w) ∧
      (∀ v ∈ piece G r x, ∀ w ∈ piece G r x, τ v = τ w → v = w) ∧
      ∀ u v, u ≠ r → v ≠ r → u ∈ piece G r x → v ∈ piece G r x → G.Adj u v →
        ¬ (∑ w ∈ (G.neighborFinset u).erase v, s (τ u) (τ w)
              < ∑ w ∈ (G.neighborFinset v).erase u, s (τ u) (τ w) ∧
            ∑ w ∈ (G.neighborFinset v).erase u, s (τ v) (τ w)
              < ∑ w ∈ (G.neighborFinset u).erase v, s (τ v) (τ w)) := by
    intro x
    by_cases hx : G.Adj r x ∧ 2 ≤ G.degree x
    swap
    · exact ⟨π₀, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
    let B : Finset A := (piece G r x).toFinset.image π₀
    have hrB : π₀ r ∈ B := Finset.mem_image_of_mem _ (Set.mem_toFinset.2 (Or.inl rfl))
    obtain ⟨σ, hσr, hσ⟩ := hpiece x hx.1 hx.2 B
      (by rw [Finset.card_image_of_injective _ π₀.injective, Set.toFinset_card]) ⟨π₀ r, hrB⟩
    let τ : V → A := fun v => if h : v ∈ piece G r x then (σ ⟨v, h⟩ : A) else π₀ v
    have hτv : ∀ v (h : v ∈ piece G r x), τ v = σ ⟨v, h⟩ := fun v h => by
      simp only [τ, dite_eq_left h]
    refine ⟨τ, fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hτv r (Or.inl rfl), hσr]
    · intro v hv
      have := (σ ⟨v, hv⟩).2
      obtain ⟨w, hw, he⟩ := Finset.mem_image.1 this
      exact ⟨w, by simpa using hw, by rw [hτv v hv, he]⟩
    · intro v hv w hw h
      rw [hτv v hv, hτv w hw] at h
      exact congrArg Subtype.val (σ.injective (Subtype.ext h))
    · intro u v hu hv hup hvp hadj hb
      -- all neighbours of a seat of the piece other than `r` lie in the piece
      have hnb : ∀ u, u ≠ r → u ∈ piece G r x → ∀ w, G.Adj u w → w ∈ piece G r x := by
        intro u hu hup w hw
        by_cases hwr : w = r
        · exact Or.inl hwr
        · exact Or.inr (reach_trans (hup.resolve_left hu) (reach_adj hw hu hwr))
      have hsum : ∀ (a : A) (u v : V) (hu : u ≠ r) (hup : u ∈ piece G r x)
          (hvp : v ∈ piece G r x),
          ∑ w ∈ ((G.induce (piece G r x)).neighborFinset ⟨u, hup⟩).erase ⟨v, hvp⟩, s a (σ w)
            = ∑ w ∈ (G.neighborFinset u).erase v, s a (τ w) := by
        intro a u v hu hup hvp
        refine Finset.sum_bij (fun w _ => (w : V)) ?_ ?_ ?_ ?_
        · rintro ⟨w, hw⟩ h
          simpa [Subtype.ext_iff] using h
        · intro w _ w' _ h
          exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
          exact ⟨⟨w, hnb u hu hup w hw.2⟩, by simpa [Subtype.ext_iff] using hw, rfl⟩
        · rintro ⟨w, hw⟩ _
          rw [hτv w hw]
      refine hσ ⟨u, hup⟩ ⟨v, hvp⟩ ((blocks_iff _ σ _ _).2 ⟨by simpa using hadj, ?_, ?_⟩)
      · simp only [others]
        have h1 := hsum (σ ⟨u, hup⟩) u v hu hup hvp
        have h2 := hsum (σ ⟨u, hup⟩) v u hv hvp hup
        rw [hτv u hup] at hb
        convert hb.1 using 1
      · simp only [others]
        have h1 := hsum (σ ⟨v, hvp⟩) u v hu hup hvp
        have h2 := hsum (σ ⟨v, hvp⟩) v u hv hvp hup
        rw [hτv v hvp] at hb
        convert hb.2 using 1
  choose τ hτ using hτ
  -- the assignment of the whole graph
  let f : V → A := fun v => if v = r ∨ v ∈ D then π₀ v else τ (rep v) v
  have hfD : ∀ v, (v = r ∨ v ∈ D) → f v = π₀ v := fun v h => ite_eq_left h
  have hfN : ∀ v, ¬ (v = r ∨ v ∈ D) → f v = τ (rep v) v := fun v h => ite_eq_right h
  have hgood : ∀ v, ¬ (v = r ∨ v ∈ D) → G.Adj r (rep v) ∧ 2 ≤ G.degree (rep v) ∧
      ∃ p : G.Walk (rep v) v, r ∉ p.support := by
    intro v hv
    push Not at hv
    obtain ⟨h1, h2⟩ := hrep v hv.1
    exact ⟨h1, hin _ v h1 hv.2 h2, h2⟩
  have hval : ∀ v, ¬ (v = r ∨ v ∈ D) → ∃ w, f v = π₀ w ∧ ¬ (w = r ∨ w ∈ D) ∧ rep w = rep v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hgood v hv
    obtain ⟨t1, t2, t3, -⟩ := hτ (rep v) h1 h2
    obtain ⟨w, hw, he⟩ := t2 v (Or.inr h3)
    have hwr : w ≠ r := by
      rintro rfl
      rw [← t1] at he
      exact hv (Or.inl (t3 v (Or.inr h3) _ (Or.inl rfl) he))
    have hw' := hw.resolve_left hwr
    refine ⟨w, by rw [hfN v hv, he], ?_, hrepeq w v (reach_trans (reach_symm hw') h3)⟩
    rintro (h | h)
    · exact hwr h
    · exact hout _ w h2 hw' h
  have hinj : Function.Injective f := by
    intro v w h
    by_cases hv : v = r ∨ v ∈ D <;> by_cases hw : w = r ∨ w ∈ D
    · rw [hfD v hv, hfD w hw] at h; exact π₀.injective h
    · obtain ⟨w', e, h1, -⟩ := hval w hw
      rw [hfD v hv, e] at h
      exact absurd (π₀.injective h ▸ hv) h1
    · obtain ⟨v', e, h1, -⟩ := hval v hv
      rw [hfD w hw, e] at h
      exact absurd (π₀.injective h ▸ hw) h1
    · obtain ⟨v', e, -, h1⟩ := hval v hv
      obtain ⟨w', e', -, h2⟩ := hval w hw
      have hvw : rep v = rep w := by
        rw [← h1, ← h2, π₀.injective (e.symm.trans (h.trans e'))]
      rw [hfN v hv, hfN w hw, hvw] at h
      obtain ⟨g1, g2, g3⟩ := hgood w hw
      obtain ⟨-, -, t3, -⟩ := hτ (rep w) g1 g2
      have g3' := (hgood v hv).2.2
      rw [hvw] at g3'
      exact t3 v (Or.inr g3') w (Or.inr g3) h
  let π : V ≃ A := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have hπf : ∀ v, π v = f v := fun v => rfl
  -- the agent on `r` does not gain
  have hroot : ∀ v, ¬ Blocks G s π r v := by
    intro v hb
    have hadj := hb.1
    by_cases hv2 : 2 ≤ G.degree v
    · obtain ⟨-, h1, -⟩ := (blocks_iff s π r v).1 hb
      have hvD : v ∉ D := fun h => by have := ((hD v).1 h).2; omega
      refine absurd h1 (not_lt.2 ?_)
      have hsub : D ⊆ (G.neighborFinset r).erase v := by
        intro l hl
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨by rintro rfl; exact hvD hl, ((hD l).1 hl).1⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hs _ _)
      refine sum_le_sum_of_card_le ?_ ?_ fun _ _ => hs _ _
      · rw [Finset.card_erase_of_mem (by simpa using hadj.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        exact hleaf v hadj hv2
      · intro w hw l hl
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwN : ¬ (w = r ∨ w ∈ D) := by
          rintro (h | h)
          · exact hw.1 h
          · exact hadj.ne (hDn w h v hw.2.symm).symm
        obtain ⟨w', e, h', -⟩ := hval w hwN
        push Not at h'
        rw [hπf, hπf, hπf, e, hfD r (Or.inl rfl), hfD l (Or.inr hl)]
        exact htop l hl w' h'.1 h'.2
    · exact not_blocks_of_degree_le_one hs π (by omega) ((blocks_comm s π r v).1 hb)
  refine ⟨π, fun u v hb => ?_⟩
  by_cases hu : u = r
  · subst hu; exact hroot v hb
  by_cases hv : v = r
  · subst hv; exact hroot u ((blocks_comm s π u _).1 hb)
  obtain ⟨hadj, hb1, hb2⟩ := (blocks_iff s π u v).1 hb
  have huD : ¬ (u = r ∨ u ∈ D) := by
    rintro (h | h)
    · exact hu h
    · exact hv (hDn u h v hadj)
  have hvD : ¬ (v = r ∨ v ∈ D) := by
    rintro (h | h)
    · exact hv h
    · exact hu (hDn v h u hadj.symm)
  have huv : rep v = rep u := hrepeq v u (reach_adj hadj.symm hv hu)
  obtain ⟨g1, g2, g3⟩ := hgood u huD
  have g4 := (hgood v hvD).2.2
  rw [huv] at g4
  obtain ⟨t1, -, -, t4⟩ := hτ (rep u) g1 g2
  have hag : ∀ a b, a ≠ r → ¬ (a = r ∨ a ∈ D) → rep a = rep u → G.Adj a b →
      π b = τ (rep u) b := by
    intro a b ha haD hae hab
    by_cases hb : b = r
    · subst hb; rw [hπf, hfD _ (Or.inl rfl), t1]
    · have hbD : ¬ (b = r ∨ b ∈ D) := by
        rintro (h | h)
        · exact hb h
        · exact ha (hDn b h a hab.symm)
      rw [hπf, hfN b hbD, hrepeq b a (reach_adj hab.symm hb ha), hae]
  have hsum : ∀ (x : A) (a b : V), a ≠ r → ¬ (a = r ∨ a ∈ D) → rep a = rep u →
      others G s π x a b = ∑ w ∈ (G.neighborFinset a).erase b, s x (τ (rep u) w) := by
    intro x a b h1 h2 h3
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rw [hag a w h1 h2 h3 hw.2]
  rw [hsum _ u v hu huD rfl, hsum _ v u hv hvD huv, hag v u hv hvD huv hadj.symm] at hb1
  rw [hsum _ u v hu huD rfl, hsum _ v u hv hvD huv, hag u v hu huD rfl hadj] at hb2
  exact t4 u v hu hv (Or.inr g3) (Or.inr g4) hadj ⟨hb1, hb2⟩

open Classical in
/-- Trees, scores `≥ 0`. The seat `r` has at least `deg x - 1` leaves for every neighbour `x` that
is not a leaf, and for every such `x` the piece behind `x` (the component of `x` in the tree without
`r`, with `r` added as a leaf) has, for the scores of every set of agents of the right size and
every one of them, a stable assignment with this agent on `r`. Then a stable assignment exists. -/
theorem stable_of_separating_seat [Fintype A] (hG : G.IsTree)
    (hcard : Fintype.card V = Fintype.card A) (s : A → A → R) (hs : ∀ x y, 0 ≤ s x y) (r : V)
    (hleaf : ∀ x, G.Adj r x → 2 ≤ G.degree x →
      G.degree x - 1 ≤ #{l | G.Adj r l ∧ G.degree l = 1})
    (hpiece : ∀ x, G.Adj r x → 2 ≤ G.degree x → ∀ B : Finset A,
      #B = Fintype.card (piece G r x) → ∀ b : B, ∃ σ : piece G r x ≃ B,
        σ ⟨r, Or.inl rfl⟩ = b ∧
          Stable (G.induce (piece G r x)) (fun a b : B => s a b) σ) :
    ∃ π : V ≃ A, Stable G s π :=
  stable_of_separating_seat_connected hG.connected hcard s hs r hleaf hpiece

end separating

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.stable_of_separating_seat_connected
#print axioms UE05Followup.stable_of_separating_seat
#print axioms UE05Followup.exists_greedy
