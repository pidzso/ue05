import Mathlib

/-!
Proposition 10.2 of the paper: a tree with `n` seats that has a seat of degree `n - 1 - k` has a
profile with two score values and without a stable assignment, if there is a set of `4k + 1`
integers in `[1, M]` with different sums of two elements and `n > 2M`, `n > (k + 1)(4k + 1) + 1`.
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

section sidon

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The seats other than `v` that are not adjacent to `v`. -/
def outside (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (Finset.univ.erase v).filter fun w => ¬ G.Adj v w

/-- The neighbours of `v` that are not leaves. -/
def innerNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ 2 ≤ G.degree w

theorem mem_outside {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ outside G v ↔ w ≠ v ∧ ¬ G.Adj v w := by
  unfold outside
  rw [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

omit [DecidableEq V] in
theorem mem_innerNbrs {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ innerNbrs G v ↔ G.Adj v w ∧ 2 ≤ G.degree w := by
  unfold innerNbrs
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The seat `v`, its neighbours and the other seats are all seats. -/
theorem card_closed_nbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    1 + G.degree v + #(outside G v) = Fintype.card V := by
  have h1 : #((Finset.univ.erase v).filter fun w => G.Adj v w) + #(outside G v)
      = #(Finset.univ.erase v) := Finset.card_filter_add_card_filter_not _
  have h2 : ((Finset.univ.erase v).filter fun w => G.Adj v w) = G.neighborFinset v := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.ne', Finset.mem_univ _⟩, h⟩⟩
  rw [h2, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
  have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- In a tree with a seat `v` of degree `n - 1 - k`, exactly `k` seats are neither `v` nor adjacent
to `v`, and at most `k` neighbours of `v` are not leaves (by the sum of the degrees). -/
theorem tree_counts {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (v : V) (k : ℕ)
    (hdeg : G.degree v + k + 1 = Fintype.card V) :
    #(outside G v) ≤ k ∧ #(innerNbrs G v) ≤ k := by
  have hc := card_closed_nbhd G v
  refine ⟨by omega, ?_⟩
  have hpos : ∀ w, w ≠ v → 1 ≤ G.degree w := by
    intro w hwv
    obtain ⟨p⟩ := hG.connected.preconnected w v
    cases p with
    | nil => exact absurd rfl hwv
    | cons h q =>
      have := (G.degree_pos_iff_exists_adj w).2 ⟨_, h⟩
      omega
  have hsub : innerNbrs G v ⊆ Finset.univ.erase v := fun w hw =>
    Finset.mem_erase.2 ⟨(mem_innerNbrs.1 hw).1.ne', Finset.mem_univ _⟩
  have hlow : ∀ w ∈ Finset.univ.erase v,
      1 + (if w ∈ innerNbrs G v then 1 else 0) ≤ G.degree w := by
    intro w hw
    have hwv := (Finset.mem_erase.1 hw).1
    by_cases h : w ∈ innerNbrs G v
    · rw [ite_eq_left h]
      have := (mem_innerNbrs.1 h).2
      omega
    · rw [ite_eq_right h]
      exact hpos w hwv
  have e1 : ∑ w ∈ Finset.univ.erase v, (1 + (if w ∈ innerNbrs G v then 1 else 0))
      = #(Finset.univ.erase v) + #(innerNbrs G v) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub,
      Finset.card_eq_sum_ones (Finset.univ.erase v), Finset.card_eq_sum_ones (innerNbrs G v)]
  have hsum : #(Finset.univ.erase v) + #(innerNbrs G v)
      ≤ ∑ w ∈ Finset.univ.erase v, G.degree w := by
    rw [← e1]
    exact Finset.sum_le_sum hlow
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hsum
  have hsplit := Finset.add_sum_erase Finset.univ (fun w => G.degree w) (Finset.mem_univ v)
  have hE := hG.card_edgeFinset
  have hD := G.sum_degrees_eq_twice_card_edges
  omega

/-- The agents that `x` likes: `x + a` for `a ∈ S`. -/
def liked (n : ℕ) (S : Finset ℕ) (x : ZMod n) : Finset (ZMod n) :=
  S.image fun a : ℕ => x + (a : ZMod n)

theorem mem_liked {n : ℕ} {S : Finset ℕ} {x y : ZMod n} :
    y ∈ liked n S x ↔ ∃ a ∈ S, x + (a : ZMod n) = y := by
  unfold liked
  exact Finset.mem_image

/-- The residues of the members of `S`. -/
def castSet (n : ℕ) (S : Finset ℕ) : Finset (ZMod n) := S.image fun a : ℕ => (a : ZMod n)

theorem mem_castSet {n : ℕ} {S : Finset ℕ} {z : ZMod n} :
    z ∈ castSet n S ↔ ∃ b ∈ S, (b : ZMod n) = z := by
  unfold castSet
  exact Finset.mem_image

/-- The profile of Proposition 10.2 with `r = 4k + 1`: agent `x` gives the score `n - 1 - r` to the
agents `x + a`, `a ∈ S`, and the score `-r` to all others. -/
def sidonScore (n k : ℕ) (S : Finset ℕ) (x y : ZMod n) : ℤ :=
  (if y ∈ liked n S x then (n : ℤ) - 1 else 0) - (4 * k + 1)

theorem sidonScore_values (n k : ℕ) (S : Finset ℕ) (x y : ZMod n) :
    sidonScore n k S x y = (n : ℤ) - 1 - (4 * k + 1) ∨ sidonScore n k S x y = -(4 * k + 1) := by
  unfold sidonScore
  by_cases h : y ∈ liked n S x
  · left; rw [ite_eq_left h]
  · right; rw [ite_eq_right h, zero_sub]

theorem sum_sidonScore (n k : ℕ) (S : Finset ℕ) (x : ZMod n) (T : Finset (ZMod n)) :
    ∑ y ∈ T, sidonScore n k S x y
      = ((n : ℤ) - 1) * #(T ∩ liked n S x) - (4 * k + 1) * #T := by
  unfold sidonScore
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The main step, for every graph: let `v` be a seat such that at most `k` seats are neither `v`
nor adjacent to `v`, and at most `k` neighbours of `v` are not leaves. Then no assignment is stable
for the profile `sidonScore`. -/
theorem sidon_not_stable {n k M : ℕ} {S : Finset ℕ} (hScard : #S = 4 * k + 1)
    (hSM : ∀ a ∈ S, 1 ≤ a ∧ a ≤ M)
    (hSidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d)
    (hn1 : 2 * M < n) (hn2 : (k + 1) * (4 * k + 1) + 1 < n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hW : #(outside G v) ≤ k) (hY : #(innerNbrs G v) ≤ k) (hcardV : Fintype.card V = n)
    (π : V ≃ ZMod n) : ¬ Stable G (sidonScore n k S) π := by
  intro hst
  have cast_inj : ∀ p q : ℕ, p < n → q < n → (p : ZMod n) = (q : ZMod n) → p = q := by
    intro p q hp hq h
    have h' := (ZMod.natCast_eq_natCast_iff' p q n).1 h
    rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at h'
  have lt1 : ∀ a ∈ S, a < n := fun a ha => by have := (hSM a ha).2; omega
  have lt2 : ∀ a ∈ S, ∀ b ∈ S, a + b < n := fun a ha b hb => by
    have := (hSM a ha).2; have := (hSM b hb).2; omega
  have hcast0 : ∀ a ∈ S, (a : ZMod n) ≠ 0 := by
    intro a ha h
    have h1 := cast_inj a 0 (lt1 a ha) (by omega) (by rw [h, Nat.cast_zero])
    have := (hSM a ha).1
    omega
  have hcast2 : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod n) + (b : ZMod n) ≠ 0 := by
    intro a ha b hb h
    have h1 := cast_inj (a + b) 0 (lt2 a ha b hb) (by omega) (by rw [Nat.cast_add, h, Nat.cast_zero])
    have := (hSM a ha).1
    omega
  have hSid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → c = a ∨ c = b := by
    intro a ha b hb c hc d hd h
    rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
    · exact Or.inl (hSidon a ha b hb c hc d hd h1 h2 h).1.symm
    · exact Or.inr (hSidon a ha b hb d hd c hc h1 h2 (by omega)).2.symm
    · exact Or.inr (hSidon b hb a ha c hc d hd h1 h2 (by omega)).1.symm
    · exact Or.inl (hSidon b hb a ha d hd c hc h1 h2 (by omega)).2.symm
  have hinj : ∀ z : ZMod n, Set.InjOn (fun a : ℕ => z + (a : ZMod n)) (S : Set ℕ) := by
    intro z p hp q hq h
    have h' : z + (p : ZMod n) = z + (q : ZMod n) := h
    exact cast_inj p q (lt1 p (Finset.mem_coe.1 hp)) (lt1 q (Finset.mem_coe.1 hq))
      (add_left_cancel h')
  have hcardL : ∀ z : ZMod n, #(liked n S z) = 4 * k + 1 := by
    intro z
    unfold liked
    rw [Finset.card_image_of_injOn (hinj z), hScard]
  -- for a seat `w`, at most two `a ∈ S` are such that `π v + a` likes the agent on `w`
  have hB2w : ∀ w : V, #(S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S) ≤ 2 := by
    intro w
    rcases Finset.eq_empty_or_nonempty
      (S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S) with h | ⟨a, ha⟩
    · exact le_of_eq_of_le (congrArg Finset.card h) (by simp)
    · rw [Finset.mem_filter, mem_castSet] at ha
      obtain ⟨haS, b, hbS, hb⟩ := ha
      have hsub : (S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S) ⊆ {a, b} := by
        intro c hc
        rw [Finset.mem_filter, mem_castSet] at hc
        obtain ⟨hcS, d, hdS, hd⟩ := hc
        have hsum : ((a + b : ℕ) : ZMod n) = ((c + d : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_add, hb, hd]; ring
        have h2 := cast_inj _ _ (lt2 a haS b hbS) (lt2 c hcS d hdS) hsum
        rcases hSid a haS b hbS c hcS d hdS h2 with h | h
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  -- the choice of `a`
  obtain ⟨B1, hB1⟩ : ∃ B : Finset ℕ, B = S.filter fun a : ℕ =>
      π.symm (π v + (a : ZMod n)) ∈ outside G v ∪ innerNbrs G v := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B : Finset ℕ, B = (outside G v).biUnion fun w =>
      S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S := ⟨_, rfl⟩
  have c1 : #B1 ≤ k + k := by
    have hsub1 : B1 ⊆ S := by rw [hB1]; exact Finset.filter_subset _ _
    have hinj1 : Set.InjOn (fun a : ℕ => π.symm (π v + (a : ZMod n))) (B1 : Set ℕ) := by
      intro p hp q hq h
      have h' : π.symm (π v + (p : ZMod n)) = π.symm (π v + (q : ZMod n)) := h
      exact hinj (π v) (Finset.mem_coe.2 (hsub1 (Finset.mem_coe.1 hp)))
        (Finset.mem_coe.2 (hsub1 (Finset.mem_coe.1 hq))) (π.symm.injective h')
    have h1 : #B1 ≤ #(outside G v ∪ innerNbrs G v) := by
      rw [← Finset.card_image_of_injOn hinj1]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      rw [hB1] at ha
      exact (Finset.mem_filter.1 ha).2
    have h2 := Finset.card_union_le (outside G v) (innerNbrs G v)
    omega
  have c2 : #B2 ≤ k + k := by
    have h1 : #B2 ≤ ∑ w ∈ outside G v,
        #(S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S) := by
      rw [hB2]; exact Finset.card_biUnion_le
    have h2 : ∑ w ∈ outside G v,
        #(S.filter fun a : ℕ => π w - π v - (a : ZMod n) ∈ castSet n S)
          ≤ ∑ _w ∈ outside G v, 2 := Finset.sum_le_sum fun w _ => hB2w w
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hcard : #(B1 ∪ B2) < #S := by
    have := Finset.card_union_le B1 B2
    omega
  obtain ⟨a, haS, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : V, ℓ = π.symm (π v + (a : ZMod n)) := ⟨_, rfl⟩
  have hπℓ : π ℓ = π v + (a : ZMod n) := by rw [hℓ]; exact π.apply_symm_apply _
  have hnW : ℓ ∉ outside G v := fun h => hnot (Finset.mem_union_left _ (by
    rw [hB1]; exact Finset.mem_filter.2 ⟨haS, Finset.mem_union_left _ (by rw [← hℓ]; exact h)⟩))
  have hnY : ℓ ∉ innerNbrs G v := fun h => hnot (Finset.mem_union_left _ (by
    rw [hB1]; exact Finset.mem_filter.2 ⟨haS, Finset.mem_union_right _ (by rw [← hℓ]; exact h)⟩))
  have hnL : ∀ w, w ≠ v → ¬ G.Adj v w → π w - π v - (a : ZMod n) ∉ castSet n S :=
    fun w hw1 hw2 h => hnot (Finset.mem_union_right _ (by
      rw [hB2]
      exact Finset.mem_biUnion.2 ⟨w, mem_outside.2 ⟨hw1, hw2⟩, Finset.mem_filter.2 ⟨haS, h⟩⟩))
  -- the seat `ℓ` is a leaf at `v`
  have hlv : ℓ ≠ v := by
    intro h
    apply hcast0 a haS
    have h2 : π v + (a : ZMod n) = π v + 0 := by rw [add_zero, ← hπℓ, h]
    exact add_left_cancel h2
  have hadj : G.Adj v ℓ := by
    by_contra h
    exact hnW (mem_outside.2 ⟨hlv, h⟩)
  have hdegℓ : G.degree ℓ ≤ 1 := by
    by_contra h
    exact hnY (mem_innerNbrs.2 ⟨hadj, by omega⟩)
  have hempty : (G.neighborFinset ℓ).erase v = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (by simpa using hadj.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  -- the agents on the other neighbours of `v`
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod n),
      T = ((G.neighborFinset v).erase ℓ).map π.toEmbedding := ⟨_, rfl⟩
  have hsumT : ∀ z : ZMod n, others G (sidonScore n k S) π z v ℓ
      = ((n : ℤ) - 1) * #(T ∩ liked n S z) - (4 * k + 1) * #T := by
    intro z
    have h1 : others G (sidonScore n k S) π z v ℓ = ∑ y ∈ T, sidonScore n k S z y := by
      rw [hT, Finset.sum_map]
      rfl
    rw [h1, sum_sidonScore]
  have hTcard : #T + 1 = G.degree v := by
    have h1 : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).2 ⟨ℓ, hadj⟩
    rw [hT, Finset.card_map, Finset.card_erase_of_mem (by simpa using hadj),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hcount := card_closed_nbhd G v
  have hy_liked : π v + (a : ZMod n) ∈ liked n S (π v) := mem_liked.2 ⟨a, haS, rfl⟩
  have hy_notT : π v + (a : ZMod n) ∉ T := by
    rw [hT, Finset.mem_map]
    rintro ⟨w, hw, hwe⟩
    have hwe' : π w = π v + (a : ZMod n) := hwe
    have hwℓ : w = ℓ := π.injective (hwe'.trans hπℓ.symm)
    exact (Finset.mem_erase.1 hw).1 hwℓ
  have hcardx : #(T ∩ liked n S (π v)) + 1 ≤ 4 * k + 1 := by
    have h1 : T ∩ liked n S (π v) ⊆ (liked n S (π v)).erase (π v + (a : ZMod n)) := by
      intro z hz
      rw [Finset.mem_inter] at hz
      refine Finset.mem_erase.2 ⟨fun h => hy_notT ?_, hz.2⟩
      rw [← h]; exact hz.1
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem hy_liked, hcardL] at h2
    omega
  have hsubL : liked n S (π ℓ) ⊆ T := by
    intro z hz
    obtain ⟨b, hbS, rfl⟩ := mem_liked.1 hz
    obtain ⟨t, ht⟩ : ∃ t : V, t = π.symm (π ℓ + (b : ZMod n)) := ⟨_, rfl⟩
    have hπt : π t = π ℓ + (b : ZMod n) := by rw [ht]; exact π.apply_symm_apply _
    have htl : t ≠ ℓ := by
      intro h
      apply hcast0 b hbS
      have h2 : π ℓ + (b : ZMod n) = π ℓ + 0 := by rw [add_zero, ← hπt, h]
      exact add_left_cancel h2
    have htv : t ≠ v := by
      intro h
      apply hcast2 a haS b hbS
      have h2 : π v + ((a : ZMod n) + (b : ZMod n)) = π v + 0 := by
        rw [add_zero, ← add_assoc, ← hπℓ, ← hπt, h]
      exact add_left_cancel h2
    have hadjt : G.Adj v t := by
      by_contra h
      apply hnL t htv h
      rw [mem_castSet]
      exact ⟨b, hbS, by rw [hπt, hπℓ]; ring⟩
    rw [hT, Finset.mem_map]
    exact ⟨t, Finset.mem_erase.2 ⟨htl, by simpa using hadjt⟩, hπt⟩
  have hn2' : ((k : ℤ) + 1) * (4 * k + 1) + 1 < n := by exact_mod_cast hn2
  apply hst v ℓ
  rw [blocks_iff]
  refine ⟨hadj, ?_, ?_⟩
  · have h0 : others G (sidonScore n k S) π (π v) ℓ v = 0 := by
      rw [others, hempty, Finset.sum_empty]
    rw [h0, hsumT]
    have e1 : ((n : ℤ) - 1) * (#(T ∩ liked n S (π v)) : ℤ) ≤ ((n : ℤ) - 1) * (4 * k) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e2 : (4 * (k : ℤ) + 1) * ((n : ℤ) - 2 - k) ≤ (4 * (k : ℤ) + 1) * (#T : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith [e1, e2, hn2']
  · have h0 : others G (sidonScore n k S) π (π ℓ) ℓ v = 0 := by
      rw [others, hempty, Finset.sum_empty]
    rw [h0, hsumT, Finset.inter_eq_right.2 hsubL, hcardL]
    have e3 : (0 : ℤ) < (4 * (k : ℤ) + 1) * ((n : ℤ) - 1 - (#T : ℤ)) :=
      mul_pos (by omega) (by omega)
    push_cast
    nlinarith [e3]

/-- Proposition 10.2 with integer scores, for one assignment. -/
theorem sidon_tree_not_stable {n k M : ℕ} {S : Finset ℕ} (hScard : #S = 4 * k + 1)
    (hSM : ∀ a ∈ S, 1 ≤ a ∧ a ≤ M)
    (hSidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d)
    (hn1 : 2 * M < n) (hn2 : (k + 1) * (4 * k + 1) + 1 < n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (v : V)
    (hdeg : G.degree v + k + 1 = n) (π : V ≃ ZMod n) : ¬ Stable G (sidonScore n k S) π := by
  have : NeZero n := ⟨by omega⟩
  have hcardV : Fintype.card V = n := (Fintype.card_congr π).trans (ZMod.card n)
  obtain ⟨h1, h2⟩ := tree_counts hG v k (by omega)
  exact sidon_not_stable hScard hSM hSidon hn1 hn2 G v h1 h2 hcardV π

end sidon

/-- Proposition 10.2. Let `k ≥ 0`, and let `S` be a set of `4k + 1` integers in `[1, M]` such that
the sums `a + b` with `a ≤ b` in `S` are all different. Let `n > 2M` and `n > (k + 1)(4k + 1) + 1`.
Then there is a profile of `n` agents with two score values such that no tree with `n` seats that
has a seat of degree `n - 1 - k` has a stable assignment. -/
theorem sidon_unstable_profile (n k M : ℕ) (S : Finset ℕ) (hScard : #S = 4 * k + 1)
    (hSM : ∀ a ∈ S, 1 ≤ a ∧ a ≤ M)
    (hSidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d)
    (hn1 : 2 * M < n) (hn2 : (k + 1) * (4 * k + 1) + 1 < n) :
    ∃ s : ZMod n → ZMod n → ℝ,
      (∀ x y, s x y = (n : ℝ) - 1 - (4 * k + 1) ∨ s x y = -(4 * k + 1)) ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTree → ∀ v : V, G.degree v + k + 1 = n → ∀ π : V ≃ ZMod n, ¬ Stable G s π := by
  refine ⟨fun x y => (sidonScore n k S x y : ℝ), fun x y => ?_,
    fun V _ _ G _ hG v hdeg π hst => ?_⟩
  · show ((sidonScore n k S x y : ℤ) : ℝ) = (n : ℝ) - 1 - (4 * k + 1) ∨
      ((sidonScore n k S x y : ℤ) : ℝ) = -(4 * k + 1)
    rcases sidonScore_values n k S x y with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · refine sidon_tree_not_stable hScard hSM hSidon hn1 hn2 G hG v hdeg π fun u w hb => hst u w ?_
    rw [blocks_iff] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · have := hb.2.1; simp only [others] at this ⊢; exact_mod_cast this
    · have := hb.2.2; simp only [others] at this ⊢; exact_mod_cast this

end UE05Followup

#print axioms UE05Followup.blocks_iff
#print axioms UE05Followup.tree_counts
#print axioms UE05Followup.sidon_not_stable
#print axioms UE05Followup.sidon_unstable_profile
