import AFTD.Prelude

/-!
# balanced_chain_bridge_obstruction

Topic: combinatorics   Node: 5010cfa4f3d5

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

In a nested sequence of cardinalities i with discrepancy at most one relative to N over ranks u to v, all N-sites reached by v cannot lie in two parts L and R of sizes at most 12 under the following conditions. At least 15 unmarked bridge sites are entirely new between u and v, and at every rank of that segment any hit of L implies all of a strip of at least three unmarked sites is present, while any hit of the strip implies all of R is present.
-/

namespace BalancedBridge

open Finset

-- The number of new positives can exceed the number of new negatives by at most two.
private theorem gain {α : Type} [DecidableEq α] {U V N B : Finset α}
    (huv : U ⊆ V) (hb : B ⊆ V) (hf : Disjoint B U) (hd : Disjoint B N)
    (hu : 2 * (U ∩ N).card ≤ U.card + 1) (hv : V.card ≤ 2 * (V ∩ N).card + 1) :
    B.card ≤ ((V ∩ N) \ U).card + 2 := by
  have es : B ∪ ((V ∩ N) \ U) ⊆ V \ U := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_sdiff.mpr ⟨hb h, disjoint_left.mp hf h⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
  have ed : Disjoint B ((V ∩ N) \ U) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx (mem_inter.mp (mem_sdiff.mp hy).1).2
  have e₁ := card_le_card es
  rw [card_union_of_disjoint ed] at e₁
  have e₂ := card_sdiff_add_card_eq_card huv
  have e₃ := card_sdiff_add_card_eq_card (show U ∩ N ⊆ V ∩ N from
    fun _ h => mem_inter.mpr ⟨huv (mem_inter.mp h).1, (mem_inter.mp h).2⟩)
  have eq : (V ∩ N) \ (U ∩ N) = (V ∩ N) \ U := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at e₃
  omega

-- A single step adding an element of the central strip adds no negative.
private theorem untouched {α : Type} [DecidableEq α] {U V N M : Finset α}
    (h : U ⊆ V) (hc : V.card = U.card+1) (hd : Disjoint M N)
    (he : ∃ x ∈ M, x ∈ V ∧ x ∉ U) : V ∩ N ⊆ U := by
  obtain ⟨x,hx,hv,hu⟩ := he
  have h₁ : (V \ U).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card h
    omega
  intro y hy
  by_contra h'
  have eq := card_le_one_iff.mp h₁ (mem_sdiff.mpr ⟨hv,hu⟩)
    (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,h'⟩)
  exact disjoint_left.mp hd hx (eq.symm ▸ (mem_inter.mp hy).2)

end BalancedBridge

open Finset BalancedBridge in

theorem balanced_chain_bridge_obstruction {α : Type} [DecidableEq α]
    (A : ℕ → Finset α) (N L R B M : Finset α) (u v : ℕ)
    (huv : u ≤ v) (hm : Monotone A)
    (hd : ∀ i, u ≤ i → i ≤ v → i ≤ 2 * (A i ∩ N).card + 1 ∧ 2 * (A i ∩ N).card ≤ i + 1)
    (hc : ∀ i, u ≤ i → i ≤ v → (A i).card = i)
    (hl : L.card ≤ 12) (hr : R.card ≤ 12) (hb : 15 ≤ B.card) (hmid : 3 ≤ M.card)
    (hBN : Disjoint B N) (hMN : Disjoint M N)
    (hb0 : Disjoint B (A u)) (hb1 : B ⊆ A v) (hn : (A v ∩ N) ⊆ L ∪ R)
    (hL : ∀ i, u ≤ i → i ≤ v → (A i ∩ L).Nonempty → M ⊆ A i)
    (hR : ∀ i, u ≤ i → i ≤ v → (A i ∩ M).Nonempty → R ⊆ A i) : False := by
  classical
  have pos (a b : ℕ) (ha : u ≤ a) (hab : a ≤ b) (hb' : b ≤ v)
      (S : Finset α) (hS : S ⊆ A b) (hf : Disjoint S (A a)) (hs : Disjoint S N) :
      S.card ≤ ((A b ∩ N) \ A a).card + 2 :=
    gain (hm hab) hS hf hs
      (by rw [hc a ha (hab.trans hb')]; exact (hd a ha (hab.trans hb')).2)
      (by rw [hc b (ha.trans hab) hb']; exact (hd b (ha.trans hab) hb').1)
  have many := pos u v le_rfl huv le_rfl B hb1 hb0 hBN
  -- Both sides of the central strip must supply new negatives.
  have start : ¬ (A u ∩ M).Nonempty := by
    intro h
    have hr₀ := hR u le_rfl huv h
    have sub : ((A v ∩ N) \ A u) ⊆ L := by
      intro x hx
      exact (mem_union.mp (hn (mem_sdiff.mp hx).1)).resolve_right
        fun hy => (mem_sdiff.mp hx).2 (hr₀ hy)
    have := (card_le_card sub).trans hl
    omega
  have last : M ⊆ A v := by
    apply hL v huv le_rfl
    by_contra h
    have sub : ((A v ∩ N) \ A u) ⊆ R := by
      intro x hx
      exact (mem_union.mp (hn (mem_sdiff.mp hx).1)).resolve_left fun hy =>
        h ⟨x, mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,hy⟩⟩
    have := (card_le_card sub).trans hr
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < M.card by omega)
  have someM : ∃ i, u ≤ i ∧ i ≤ v ∧ (A i ∩ M).Nonempty :=
    ⟨v,huv,le_rfl,w,mem_inter.mpr ⟨last hw,hw⟩⟩
  have allM : ∃ i, u ≤ i ∧ i ≤ v ∧ M ⊆ A i := ⟨v,huv,le_rfl,last⟩
  let p := Nat.find someM
  let q := Nat.find allM
  obtain ⟨up,pv,hp⟩ : u ≤ p ∧ p ≤ v ∧ (A p ∩ M).Nonempty := Nat.find_spec someM
  obtain ⟨uq,qv,hq⟩ : u ≤ q ∧ q ≤ v ∧ M ⊆ A q := Nat.find_spec allM
  have pu : u < p := lt_of_le_of_ne up (fun eq => start (eq.symm ▸ hp))
  have pq : p ≤ q := Nat.find_min' someM ⟨uq,qv,w,mem_inter.mpr ⟨hq hw,hw⟩⟩
  have noP : ¬ (A (p-1) ∩ M).Nonempty := fun h =>
    Nat.find_min someM (show p-1 < p by omega) ⟨by omega,by omega,h⟩
  have noQ : ¬ M ⊆ A (q-1) := fun h =>
    Nat.find_min allM (show q-1 < q by omega) ⟨by omega,by omega,h⟩
  have cleanP : A p ∩ N ⊆ A (p-1) := by
    refine untouched (hm (by omega)) ?_ hMN ?_
    · rw [hc p up pv, hc (p-1) (by omega) (by omega)]
      omega
    · obtain ⟨x,hx⟩ := hp
      obtain ⟨ax,mx⟩ := mem_inter.mp hx
      exact ⟨x,mx,ax,fun h => noP ⟨x,mem_inter.mpr ⟨h,mx⟩⟩⟩
  have cleanQ : A q ∩ N ⊆ A (q-1) := by
    refine untouched (hm (by omega)) ?_ hMN ?_
    · rw [hc q uq qv, hc (q-1) (by omega) (by omega)]
      omega
    · obtain ⟨x,hx,hx'⟩ := not_subset.mp noQ
      exact ⟨x,hx,hq hx,hx'⟩
  -- Between first touching the strip and finishing it, neither side can contribute.
  have empty : ((A q ∩ N) \ A (p-1)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    have nx := (mem_inter.mp hx').2
    rcases mem_union.mp (hn (mem_inter.mpr ⟨hm qv (mem_inter.mp hx').1,nx⟩)) with side | side
    · exact noQ (hL (q-1) (by omega) (by omega) ⟨x,mem_inter.mpr ⟨cleanQ hx',side⟩⟩)
    · exact hx'' (cleanP (mem_inter.mpr ⟨hR p up pv hp side,nx⟩))
  have endBound := pos (p-1) q (by omega) (by omega) qv M hq
    (disjoint_left.mpr fun x mx ax => noP ⟨x,mem_inter.mpr ⟨ax,mx⟩⟩) hMN
  rw [empty,card_empty] at endBound
  omega
