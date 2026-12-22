import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalExceedingIndepRatioConnected
import AFTD.Kb.Tcs.MinimalExceedingIndepRatioExpansionOfGraph
import AFTD.Kb.Tcs.ClosedNeighborSet
import AFTD.Kb.Tcs.G

/-!
# minimal_exceeding_indep_ratio_expansion

Topic: combinatorics   Node: 5b1f63f4a5e4

Provenance: formalization of a published result. Source: arXiv:2612.30807 Lemma 2.2

Let c > 0 and let F be a finite simple graph such that |V(F)| > c alpha(F). If H is an induced subgraph of F of minimum order subject to |V(H)| > c alpha(H), then H is connected, and for every nonempty independent set I of H, the closed neighborhood satisfies |N_H[I]| > c |I|.
-/

def minimal_exceeding_indep_ratio_expansion_t {V : Type*} (s : Set V) (s' : Set s) : Set V :=
  { a : V | ∃ h : a ∈ s, (⟨a, h⟩ : s) ∈ s' }

def minimal_exceeding_indep_ratio_expansion_e {V : Type*} (s : Set V) (s' : Set s) :
    s' ≃ minimal_exceeding_indep_ratio_expansion_t s s' :=
  Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ s) (· ∈ s')

def minimal_exceeding_indep_ratio_expansion_iso {V : Type*} (F : SimpleGraph V) (s : Set V) (s' : Set s) :
    (F.induce s).induce s' ≃g F.induce (minimal_exceeding_indep_ratio_expansion_t s s') where
  toEquiv := minimal_exceeding_indep_ratio_expansion_e s s'
  map_rel_iff' := by
    intro ⟨⟨u, hu⟩, hu'⟩ ⟨⟨v, hv⟩, hv'⟩
    rfl

theorem minimal_exceeding_indep_ratio_expansion_indepNum_le_of_iso
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.indepNum ≤ G'.indepNum := by
  obtain ⟨A, hA⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  let A' : Finset W := A.map e.toEquiv.toEmbedding
  have hA' : G'.IsIndepSet (A' : Set W) := by
    have hAind := hA.isIndepSet
    rw [SimpleGraph.isIndepSet_iff] at hAind ⊢
    intro x hx y hy hxy
    simp only [Finset.mem_coe, A', Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    intro hadj
    have h_adj : G.Adj a b := (e.map_rel_iff).mp hadj
    exact hAind (show a ∈ (A : Set V) from ha) (show b ∈ (A : Set V) from hb)
      (fun hab => hxy (by rw [hab])) h_adj
  have hcard : A'.card = G.indepNum := by
    rw [Finset.card_map, hA.card_eq]
  have hle := hA'.card_le_indepNum
  rw [hcard] at hle
  exact hle

theorem minimal_exceeding_indep_ratio_expansion_indepNum_eq_of_iso
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.indepNum = G'.indepNum :=
  le_antisymm (minimal_exceeding_indep_ratio_expansion_indepNum_le_of_iso e)
    (minimal_exceeding_indep_ratio_expansion_indepNum_le_of_iso e.symm)

/-- Neighborhood expansion and connectedness in minimal induced subgraphs exceeding the independence ratio (Lemma 2.2). -/
theorem minimal_exceeding_indep_ratio_expansion
    {V : Type*} [Fintype V] (F : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hF : c * (F.indepNum : ℝ) < Fintype.card V)
    (s : Set V)
    (hs : c * ((F.induce s).indepNum : ℝ) < Nat.card s)
    (hmin : ∀ t : Set V, c * ((F.induce t).indepNum : ℝ) < Nat.card t → Nat.card s ≤ Nat.card t) :
    (F.induce s).Connected ∧
    ∀ (I : Set s), (F.induce s).IsIndepSet I → I.Nonempty →
      c * (Nat.card I : ℝ) < Nat.card (closed_neighbor_set (F.induce s) I) := by
  classical
  have hs_card : Nat.card s = Fintype.card s := Nat.card_eq_fintype_card
  have hH : c * ((F.induce s).indepNum : ℝ) < Fintype.card s := by
    rw [← hs_card]
    exact hs
  have hmin' : ∀ (s' : Set s), s' ≠ Set.univ → (Nat.card s' : ℝ) ≤ c * (((F.induce s).induce s').indepNum : ℝ) := by
    intro s' hs'
    let t := minimal_exceeding_indep_ratio_expansion_t s s'
    have hindep_eq : ((F.induce s).induce s').indepNum = (F.induce t).indepNum :=
      minimal_exceeding_indep_ratio_expansion_indepNum_eq_of_iso
        (minimal_exceeding_indep_ratio_expansion_iso F s s')
    have hcard_eq : Nat.card s' = Nat.card t :=
      Nat.card_congr (minimal_exceeding_indep_ratio_expansion_e s s')
    have hts_ss : t ⊂ s := by
      refine ⟨?_, ?_⟩
      · rintro x ⟨hxs, _⟩
        exact hxs
      · intro hst
        apply hs'
        ext ⟨x, hx⟩
        simp only [Set.mem_univ, iff_true]
        have : x ∈ t := hst hx
        rcases this with ⟨hx2, hx'⟩
        have : (⟨x, hx2⟩ : s) = ⟨x, hx⟩ := Subtype.ext rfl
        rwa [this] at hx'
    have hcard_lt : Nat.card t < Nat.card s := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard hts_ss
    by_contra! hcontra
    rw [hcard_eq, hindep_eq] at hcontra
    have hle := hmin t hcontra
    omega
  constructor
  · exact minimal_exceeding_indep_ratio_connected (F.induce s) c hc hH hmin'
  · intro I hI hne
    exact minimal_exceeding_indep_ratio_expansion_of_graph (F.induce s) c hc hH hmin' I hI hne
