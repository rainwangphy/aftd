import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.G

/-!
# unicyclic_graph_induction_from_cycle_by_leaf_additions

Topic: graphs   Node: 7a1a483098c4

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Every fixed-girth unicyclic graph is isomorphic to one obtained from its girth cycle by repeatedly adjoining one leaf. The statement is the induction principle for any property closed under a relabeled single-leaf attachment.
-/

open SimpleGraph Finset
namespace UnicyclicLeaf

theorem boundary {V : Type*} {G : SimpleGraph V} (s : Set V) {u v : V} (w : G.Walk u v)
    (hu : u∈s) (hv : v∉s) : ∃ x∈s, ∃ y∉s, G.Adj x y := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons u t v e w ih =>
    by_cases ht : t∈s
    · exact ih ht hv
    · exact ⟨u,hu,t,ht,e⟩

def extend {U V : Type*} {C : SimpleGraph U} {G : SimpleGraph V} (f : Copy C G)
    (r : U) (v : V) (hv : v∉Set.range f) (hadj : G.Adj (f r) v) :
    Copy (tree_attach_pendant_path 1 C r) G where
  toHom := {
    toFun := Sum.elim (fun _ => v) f
    map_rel' := by
      rintro (i|u) (j|w) h
      · have h' : i.val+1=j.val ∨ j.val+1=i.val := h
        have := i.isLt;have := j.isLt;omega
      · have h' : i.val=0 ∧ w=r := h;simpa [h'.2] using hadj.symm
      · have h' : j.val=0 ∧ u=r := h;simpa [h'.2] using hadj
      · exact f.toHom.map_rel' h }
  injective' := by
    rintro (i|u) (j|w) h
    · rw [Subsingleton.elim i j]
    · exact (hv ⟨w,h.symm⟩).elim
    · exact (hv ⟨u,h⟩).elim
    · exact congrArg Sum.inr (f.injective h)

noncomputable def isoOfCounts {U V : Type*} [Fintype U] [Fintype V] {C : SimpleGraph U} {G : SimpleGraph V}
    (f : Copy C G) (hc : Fintype.card U=Fintype.card V) (he : Nat.card C.edgeSet=Nat.card G.edgeSet) :
    C ≃g G := by
  classical
  have hb := (Fintype.bijective_iff_injective_and_card (f : U→V)).2 ⟨f.injective,hc⟩
  have eb := (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).2
    ⟨f.mapEdgeSet.injective,by simpa only [Nat.card_eq_fintype_card] using he⟩
  refine ⟨Equiv.ofBijective _ hb,?_⟩
  intro x y
  change G.Adj (f x) (f y) ↔ C.Adj x y
  refine ⟨fun h => ?_,fun h => f.toHom.map_rel' h⟩
  obtain ⟨e,hfe⟩ := eb.2 ⟨s(f x,f y),h⟩
  have eqn : Sym2.map (f : U → V) e.val=Sym2.map f s(x,y) := congrArg Subtype.val hfe
  have ev := Sym2.map.injective f.injective eqn
  change s(x,y)∈C.edgeSet;rw [←ev];exact e.property

end UnicyclicLeaf

theorem unicyclic_graph_induction_from_cycle_by_leaf_additions
    (n g : ℕ) (hg : 3≤g) (G : SimpleGraph (Fin n)) (hG : is_unicyclic G) (hC : G.girth=g)
    (P : (p : ℕ) → SimpleGraph (Fin p) → Prop)
    (base : P g (cycleGraph g))
    (step : ∀ (p : ℕ) (H : SimpleGraph (Fin p)) (r : Fin p) (J : SimpleGraph (Fin (p+1))),
      P p H → Nonempty (J ≃g tree_attach_pendant_path 1 H r) → P (p+1) J) :
    ∃ J : SimpleGraph (Fin n), P n J ∧ Nonempty (J ≃g G) := by
  classical
  have hnac : ¬G.IsAcyclic := by intro h;rw [h.girth_eq_zero] at hC;omega
  obtain ⟨v,z,hz,hℓ⟩ := exists_girth_eq_length.mpr hnac
  have ic : cycleGraph g ⊑ G := (cycleGraph_isContained_iff (by omega)).2 ⟨v,z,hz,hℓ.symm.trans hC⟩
  obtain ⟨f₀⟩ := ic
  have hgn : g≤n := by simpa using Fintype.card_le_of_injective _ f₀.injective
  have ce : Nat.card (cycleGraph g).edgeSet=g := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hg
    have e : g=k+3 := by omega
    rw [e,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,CycleHit.edge_count]
  let OK (p : ℕ) := g≤p ∧ ∃ H : SimpleGraph (Fin p), P p H ∧ Nat.card H.edgeSet=p ∧ H ⊑ G
  let S := (range (n+1)).filter OK
  have bb : g∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),le_refl _,_,base,ce,⟨f₀⟩⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image S id ⟨g,bb⟩
  obtain ⟨hb,hgood⟩ := mem_filter.mp hp
  have hpn := mem_range.mp hb
  obtain ⟨hgp,H,hP,hE,⟨f⟩⟩ := hgood
  by_cases hn : p=n
  · subst p
    refine ⟨H,hP,⟨UnicyclicLeaf.isoOfCounts f rfl ?_⟩⟩
    rw [hE,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    simpa only [Fintype.card_fin] using hG.2.symm
  have ns : ¬Function.Surjective (f : Fin p→Fin n) := by
    intro h
    have e := Fintype.card_of_bijective (show Function.Bijective (f : Fin p→Fin n) from ⟨f.injective,h⟩)
    simpa only [Fintype.card_fin] using hn (by simpa only [Fintype.card_fin] using e)
  obtain ⟨w,hw⟩ := not_forall.mp ns
  let u : Fin p := ⟨0,by omega⟩
  obtain ⟨walk⟩ := hG.1 (f u) w
  obtain ⟨_,⟨r,rfl⟩,v,hv,hv'⟩ := UnicyclicLeaf.boundary (Set.range (f : Fin p→Fin n)) walk ⟨u,rfl⟩ hw
  let A := tree_attach_pendant_path 1 H r
  let e : Fin 1 ⊕ Fin p ≃ Fin (p+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 p))
  let J := A.map e
  let i : A ≃g J := SimpleGraph.Iso.map e A
  have grow := (UnicyclicLeaf.extend f r v hv hv').comp i.symm.toCopy
  have ec : Nat.card J.edgeSet=p+1 := by
    rw [←Nat.card_congr i.mapEdgeSet,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    change (tree_attach_pendant_path 1 H r).edgeFinset.card=p+1
    rw [tree_attach_pendant_path_edge_count_positive 1 H r (by decide),SimpleGraph.edgeFinset_card,
      ←Nat.card_eq_fintype_card,hE]
  have ok : p+1∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,J,step p H r J hP ⟨i.symm⟩,ec,⟨grow⟩⟩
  have hh : p+1≤p := hmax _ ok
  omega
