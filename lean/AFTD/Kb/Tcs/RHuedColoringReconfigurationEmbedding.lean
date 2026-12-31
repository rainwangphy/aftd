import AFTD.Prelude
import AFTD.Kb.Tcs.IsRHuedColoring
import AFTD.Kb.Tcs.RHuedReconfigurationGraph
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph
import AFTD.Kb.Tcs.LeWitnessAuxiliaryGraph
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph

/-!
# r_hued_coloring_reconfiguration_embedding

Topic: graphs   Node: 582821f151bf

Provenance: formalization of a published result. Source: arXiv:2612.46373 Proposition 2.2(3)

Let G be a finite simple graph, let k and r be natural numbers, and let W be a witness system of G with parameter r. There exists an induced subgraph embedding f from the k-coloring reconfiguration graph of the witness auxiliary graph witness_auxiliary_graph G W into the (k,r)-coloring reconfiguration graph of G such that for every proper k-coloring c of witness_auxiliary_graph G W, the underlying coloring of f c is c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W)).
-/

/-- The k-coloring reconfiguration graph of Q_W embeds as an induced subgraph into R_k^r(G) via restriction. -/
theorem r_hued_coloring_reconfiguration_embedding
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) (W : V → Finset V) (hW : is_witness_system G r W) :
    ∃ (f : simple_graph_reconfiguration_graph (witness_auxiliary_graph G W) k ↪g
           r_hued_reconfiguration_graph G k r),
      ∀ c, (f c).1 = c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W)) := by
  have h_r_hued : ∀ c : (witness_auxiliary_graph G W).Coloring (Fin k),
      is_r_hued_coloring G r (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) := by
    intro c v
    have hW_sub : W v ⊆ G.neighborFinset v := hW.1 v
    have hW_card : (W v).card = min (G.degree v) r := hW.2 v
    have hinj : ∀ x ∈ W v, ∀ y ∈ W v, c x = c y → x = y := by
      intro x hx y hy hxy
      by_contra hne
      have hadj : (witness_auxiliary_graph G W).Adj x y := ⟨hne, Or.inr ⟨v, hx, hy⟩⟩
      exact c.map_rel hadj hxy
    have himg_card : ((W v).image c).card = (W v).card :=
      Finset.card_image_of_injOn (fun x hx y hy => hinj x hx y hy)
    have himg_sub : (W v).image c ⊆ (G.neighborFinset v).image (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) := by
      intro color hcolor
      rcases Finset.mem_image.mp hcolor with ⟨u, hu, rfl⟩
      exact Finset.mem_image.mpr ⟨u, hW_sub hu, rfl⟩
    rw [← hW_card, ← himg_card]
    exact Finset.card_le_card himg_sub

  let toFun : (witness_auxiliary_graph G W).Coloring (Fin k) →
      { c : G.Coloring (Fin k) // is_r_hued_coloring G r c } :=
    fun c => ⟨c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W)), h_r_hued c⟩

  have hinj : Function.Injective toFun := by
    intro c₁ c₂ h
    have h1 : (toFun c₁).1 = (toFun c₂).1 := congr_arg Subtype.val h
    apply DFunLike.ext
    intro v
    exact DFunLike.congr_fun h1 v

  let emb : simple_graph_reconfiguration_graph (witness_auxiliary_graph G W) k ↪g
            r_hued_reconfiguration_graph G k r :=
    { toFun := toFun
      inj' := hinj
      map_rel_iff' := by
        intro c₁ c₂
        rfl }

  refine ⟨emb, fun c => rfl⟩
