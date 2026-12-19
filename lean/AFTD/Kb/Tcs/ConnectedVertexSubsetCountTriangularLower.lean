import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.RootedConnectedSetsByOrderGeTerminalPrefix
import AFTD.Kb.Tcs.TwoConnectedGraphHasBipolarPrefixSuffixOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# connected_vertex_subset_count_triangular_lower

Topic: graphs   Node: f1b36700396a

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Every connected finite simple graph on n vertices has at least n(n+1)/2 nonempty connected induced vertex sets.
-/

open Finset in
theorem connected_vertex_subset_count_triangular_lower {V : Type} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) :
    Fintype.card V * (Fintype.card V + 1) ≤ 2 * connected_vertex_subset_count G := by
  classical
  let sets (U : Finset V) := univ.filter (fun T : Finset V => T ⊆ U ∧ BipolarCut1491.Conn G T)
  have grow (U : Finset V) (hU : BipolarCut1491.Conn G U) (v : V) (hv : v ∈ U)
      (k : ℕ) (hk : k < U.card) : ∃ T ∈ sets U, v ∈ T ∧ T.card = k+1 := by
    obtain ⟨T,ht,ht',eq,c⟩ := RootGrow1525.extendTo G hU (singleton_subset_iff.mpr hv)
      (singleton_nonempty _) (BipolarCut1491.single G v) (k+1) (by simp) hk
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,ht',c⟩,singleton_subset_iff.mp ht,eq⟩
  have lower (n : ℕ) (U : Finset V) (hn : U.card = n) (hU : BipolarCut1491.Conn G U) :
      n * (n+1) ≤ 2 * (sets U).card := by
    induction n generalizing U with
    | zero => simp
    | succ n ih =>
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
      obtain ⟨S,hs,hSU,hsize⟩ : ∃ S : Finset V, S.card=n ∧ S ⊆ U ∧
          n * (n+1) ≤ 2 * (sets S).card := by
        cases n with
        | zero => exact ⟨∅,by simp,empty_subset _,by simp⟩
        | succ n =>
          obtain ⟨S,m,_,e⟩ := grow U hU x hx n (by omega)
          obtain ⟨_,a,b⟩ := mem_filter.mp m
          exact ⟨S,e,a,ih S e b⟩
      obtain ⟨v,hv,hvs⟩ := exists_mem_notMem_of_card_lt_card (show S.card < U.card by omega)
      have sub : sets S ⊆ sets U := by
        intro T h
        obtain ⟨ht,h1,h2⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨ht,h1.trans hSU,h2⟩
      have diff : (range (n+1)).card ≤ (sets U \ sets S).card := by
        apply card_le_card_of_surjOn (fun T : Finset V => T.card - 1)
        intro k hk
        obtain ⟨T,m,t,e⟩ := grow U hU v hv k (by simpa [hn] using mem_range.mp hk)
        have hnot : T ∉ sets S := fun h => hvs ((mem_filter.mp h).2.1 t)
        exact ⟨T,mem_sdiff.mpr ⟨m,hnot⟩,by simp [e]⟩
      rw [card_range,card_sdiff_of_subset sub] at diff
      have := card_le_card sub
      nlinarith [show n+1+(sets S).card ≤ (sets U).card by omega]
  have conn : BipolarCut1491.Conn G (univ : Finset V) := by
    change (G.induce ((univ : Finset V) : Set V)).Connected
    rw [coe_univ]
    exact (CycleCut1491.full_iff G).2 hc
  have h := lower _ _ card_univ conn
  simpa [sets,BipolarCut1491.Conn,connected_vertex_subset_count] using h
