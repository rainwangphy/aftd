import AFTD.Prelude
import AFTD.Kb.Tcs.Op3721RamseyArrowingP4BoxK3
import AFTD.Kb.Tcs.Op3721RamseyArrowingStarBoxClique
import AFTD.Kb.Tcs.Op223TreeFinFourIsoPathOrStar
import AFTD.Kb.Tcs.SimpleGraphSizeRamseyArrows
import AFTD.Kb.Tcs.G

/-!
# op_3721_ramsey_arrowing_order_four

Topic: graphs   Node: 00c704844c00

Provenance: helper lemma. arXiv:2612.20314 Question 20, Ramsey Non-equivalence of Trees

For every finite vertex type V with card V = 4 and every tree T on V, the Cartesian product of T with the complete graph on Fin 3 arrows T in two colors: every 2-edge-coloring of T □ completeGraph (Fin 3) contains a monochromatic copy of T.
-/

def op_3721_ramsey_arrowing_order_four_boxProdCongrLeft
    {α α' β : Type*} {G : SimpleGraph α} {G' : SimpleGraph α'}
    (H : SimpleGraph β) (e : G ≃g G') : (G □ H) ≃g (G' □ H) where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl β)
  map_rel_iff' := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [SimpleGraph.boxProd_adj, e.map_rel_iff]

def op_3721_ramsey_arrowing_order_four_mapIsoSub
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (R : SimpleGraph V) (_hR : R ≤ G) : SimpleGraph V' where
  Adj x y := R.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => R.loopless.irrefl _ h⟩

def op_3721_ramsey_arrowing_order_four_subIso
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (R : SimpleGraph V) (hR : R ≤ G) :
    R ≃g op_3721_ramsey_arrowing_order_four_mapIsoSub e R hR where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    dsimp [op_3721_ramsey_arrowing_order_four_mapIsoSub]
    simp

theorem op_3721_ramsey_arrowing_order_four_mapIsoSub_le
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (R : SimpleGraph V) (hR : R ≤ G) :
    op_3721_ramsey_arrowing_order_four_mapIsoSub e R hR ≤ G' := by
  intro x y h
  dsimp [op_3721_ramsey_arrowing_order_four_mapIsoSub] at h
  have : G.Adj (e.symm x) (e.symm y) := hR h
  exact e.symm.map_rel_iff.mp this

def op_3721_ramsey_arrowing_order_four_sdiffIso
    {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (R : SimpleGraph V) (hR : R ≤ G) :
    (G \ R) ≃g (G' \ op_3721_ramsey_arrowing_order_four_mapIsoSub e R hR) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    dsimp [op_3721_ramsey_arrowing_order_four_mapIsoSub, sdiff]
    simp [e.map_rel_iff]

def op_3721_ramsey_arrowing_order_four_Copy_congr
    {α α' β β' : Type*} {A : SimpleGraph α} {A' : SimpleGraph α'}
    {B : SimpleGraph β} {B' : SimpleGraph β'}
    (eA : A' ≃g A) (eB : B ≃g B') (c : A.Copy B) : A'.Copy B' where
  toHom := eB.toHom.comp (c.toHom.comp eA.toHom)
  injective' := eB.injective.comp (c.injective'.comp eA.injective)

theorem op_3721_ramsey_arrowing_order_four_IsContained_congr
    {α α' β β' : Type*} {A : SimpleGraph α} {A' : SimpleGraph α'}
    {B : SimpleGraph β} {B' : SimpleGraph β'}
    (eA : A' ≃g A) (eB : B ≃g B') (h : A.IsContained B) : A'.IsContained B' := by
  rcases h with ⟨c⟩
  exact ⟨op_3721_ramsey_arrowing_order_four_Copy_congr eA eB c⟩

theorem op_3721_ramsey_arrowing_order_four_arrows_congr
    {V V' α α' β β' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    {F : SimpleGraph α} {F' : SimpleGraph α'}
    {H : SimpleGraph β} {H' : SimpleGraph β'}
    (eG : G ≃g G') (eF : F ≃g F') (eH : H ≃g H')
    (h : simple_graph_size_ramsey_arrows G' F' H') :
    simple_graph_size_ramsey_arrows G F H := by
  intro R hR
  let R' := op_3721_ramsey_arrowing_order_four_mapIsoSub eG R hR
  have hR' : R' ≤ G' := op_3721_ramsey_arrowing_order_four_mapIsoSub_le eG R hR
  rcases h R' hR' with hF' | hH'
  · left
    exact op_3721_ramsey_arrowing_order_four_IsContained_congr eF
      (op_3721_ramsey_arrowing_order_four_subIso eG R hR).symm hF'
  · right
    exact op_3721_ramsey_arrowing_order_four_IsContained_congr eH
      (op_3721_ramsey_arrowing_order_four_sdiffIso eG R hR).symm hH'

theorem op_3721_ramsey_arrowing_order_four_arrows_tree_iso
    {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    (e : T ≃g T')
    (h : simple_graph_size_ramsey_arrows
      (T' □ SimpleGraph.completeGraph (Fin 3)) T' T') :
    simple_graph_size_ramsey_arrows
      (T □ SimpleGraph.completeGraph (Fin 3)) T T :=
  op_3721_ramsey_arrowing_order_four_arrows_congr
    (op_3721_ramsey_arrowing_order_four_boxProdCongrLeft (SimpleGraph.completeGraph (Fin 3)) e) e e h

/-- Every tree T on 4 vertices satisfies T □ K₃ → (T)₂. -/
theorem op_3721_ramsey_arrowing_order_four :
    ∀ {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hcard : Fintype.card V = 4),
      simple_graph_size_ramsey_arrows
        (T □ SimpleGraph.completeGraph (Fin 3)) T T := by
  intro V _ T hT hcard
  let e := Fintype.equivFinOfCardEq hcard
  let e_iso : T ≃g SimpleGraph.map e T := SimpleGraph.Iso.map e T
  have hT' : (SimpleGraph.map e T).IsTree := e_iso.isTree_iff.mp hT
  rcases op223_tree_fin_four_iso_path_or_star (SimpleGraph.map e T) hT' with ⟨⟨iso⟩⟩ | ⟨⟨iso⟩⟩
  · exact op_3721_ramsey_arrowing_order_four_arrows_tree_iso (e_iso.trans iso)
      op_3721_ramsey_arrowing_p4_box_k3
  · exact op_3721_ramsey_arrowing_order_four_arrows_tree_iso (e_iso.trans iso)
      (op_3721_ramsey_arrowing_star_box_clique 4 (by norm_num))
