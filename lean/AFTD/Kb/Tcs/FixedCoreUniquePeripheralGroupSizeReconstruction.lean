import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreUniqueLightestPeripheralGroupReconstruction
import AFTD.Kb.Tcs.TerminalFlagAlternatingTightExtensionsFilterClosedPrefixes
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreSingleRecognizableSideReconstruction
import AFTD.Kb.Tcs.FixedCoreFlatExtensionPrefixTests
import AFTD.Kb.Tcs.FixedCoreSelectedStarExteriorReconstruction
import AFTD.Kb.Tcs.TerminalGraftMetricHullExactDecomposition
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.G

/-!
# fixed_core_unique_peripheral_group_size_reconstruction

Topic: graphs   Node: 4fc2afabd932

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

On a reduced known tree, a peripheral group with a sibling count occurring at no other terminal of the trimmed tree suffices for complete attachment reconstruction, without requiring it to have the fewest siblings. At least two tips must remain outside this group.
-/

open TerminalHubGeometry
open Finset SimpleGraph NearestOneWord GraftLeaves PeripheralCompletion
namespace UniquePeripheral
private theorem iso_hull {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {G : SimpleGraph U} {H : SimpleGraph V} (hc : G.Connected) (e : G ≃g H) (S : Finset U) :
    tree_metric_hull H (S.image e)=(tree_metric_hull G S).image e := by
  classical
  have iso (x y : U) : H.dist (e x) (e y)=G.dist x y := by
    obtain ⟨w,hw⟩:=(hc x y).exists_walk_length_eq_dist
    obtain ⟨v,hv⟩:=((hc x y).map e.toHom).exists_walk_length_eq_dist
    exact le_antisymm (by simpa [hw] using SimpleGraph.dist_le (w.map e.toHom))
      (by simpa [hv] using SimpleGraph.dist_le (v.map e.symm.toHom))
  ext z
  obtain ⟨x,rfl⟩:=e.surjective z
  rw [e.injective.mem_finset_image,tree_metric_hull_mem,tree_metric_hull_mem]
  constructor
  · rintro ⟨u,hu,v,hv,dist⟩
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact ⟨i,hi,j,hj,by simpa only [iso] using dist⟩
  · rintro ⟨u,hu,v,hv,dist⟩
    exact ⟨e u,mem_image_of_mem _ hu,e v,mem_image_of_mem _ hv,by simpa only [iso] using dist⟩

private theorem late {v q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (H : SimpleGraph V)
    (hc : H.Connected) (f : Fin q → V) (e : G ≃g GraftLeaves.graph H f)
    (labels : ∀ i,e (t i)=.inr i) (S : Finset (Fin q)) (enough : 2≤S.card) :
    observed G t S=size H f S := by
  have mapT : (S.image t).image e=S.image (Sum.inr : Fin q → V⊕Fin q) := by
    rw [image_image]; exact image_congr (fun i _ => labels i)
  have old:=iso_hull ht.connected e (S.image t)
  rw [mapT] at old
  have a:=congrArg Finset.card old
  rw [card_image_of_injective _ e.injective] at a
  have cardS : (S.image (Sum.inr : Fin q → V⊕Fin q)).card=S.card :=
    card_image_of_injective _ Sum.inr_injective
  have h:=terminal_graft_metric_hull_exact_decomposition H f hc (S.image Sum.inr) (by rwa [cardS])
  have project : (S.image (Sum.inr : Fin q → V⊕Fin q)).image (foot f)=S.image f := by rw [image_image]; rfl
  have take : (S.image (Sum.inr : Fin q → V⊕Fin q)).toRight=S := by ext; simp
  rw [h,card_disjSum,project,take] at a
  rw [observed,if_neg (by omega : S.card≠1),PuncturedTerminal.span]
  exact a.symm
end UniquePeripheral

namespace UniquePeripheral
open TerminalHullClosure

theorem complete {n q : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (tree : H.IsTree)
    (f : Fin q → Fin n) (c : Fin n) (tip : H.degree c=1)
    (uniqueSize : ∀ y,H.degree y=1 → (fiber f y).card=(fiber f c).card → y=c)
    (S : Finset (Fin q)) (pos : S.Nonempty) (card : S.card = (fiber f c)ᶜ.card)
    (one : (tree_metric_hull H (S.image f)).card + 1 = n) :
    close H f S = S ↔ S = (fiber f c)ᶜ := by
  classical
  constructor
  · intro closed
    have miss : ∃ y, H.degree y=1 ∧ y∉S.image f := by
      by_contra! h
      rw [tree_metric_hull_of_all_terminals tree (pos.image f) h,card_univ,Fintype.card_fin] at one
      omega
    obtain ⟨y,hy,out⟩ := miss
    have no : y ∉ tree_metric_hull H (S.image f) := by
      rwa [tree_metric_hull_terminal_iff tree _ hy]
    have shape : tree_metric_hull H (S.image f) = ({y} : Finset (Fin n))ᶜ := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_compl,mem_singleton]
        exact fun eq => no (eq ▸ hx)
      · rw [card_compl,Fintype.card_fin,card_singleton]; omega
    have eq : S = (fiber f y)ᶜ := by
      rw [← closed]
      ext i
      simp only [close,mem_filter,mem_univ,true_and,shape,mem_compl,mem_singleton,PeripheralCompletion.fiber]
    have sz : (fiber f y).card = (fiber f c).card := by
      rw [eq,card_compl,card_compl] at card
      have := card_le_univ (fiber f y)
      have := card_le_univ (fiber f c)
      omega
    rwa [← uniqueSize y hy sz]
  · rintro rfl
    apply Subset.antisymm _ (contains ..)
    intro i hi
    have mem := (mem_filter.mp hi).2
    apply mem_compl.mpr
    intro hh
    rw [show f i=c from (mem_filter.mp hh).2,tree_metric_hull_terminal_iff tree _ tip] at mem
    obtain ⟨j,hj,eq⟩ := mem_image.mp mem
    exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,eq⟩)
end UniquePeripheral

open Finset SimpleGraph PeripheralCompletion OrientedTreeSide in
theorem fixed_core_unique_peripheral_group_size_reconstruction {v n m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (tree : H.IsTree)
    (f : Fin q → Fin n) (e : G ≃g GraftLeaves.graph H f) (mark : ∀ i,e (t i)=.inr i)
    (c : Fin n) (tip : H.degree c=1) (enough : 2≤(fiber f c)ᶜ.card)
    (uniqueSize : ∀ y,H.degree y=1 → (fiber f y).card=(fiber f c).card → y=c)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ j : G ≃g G,∃ g : Equiv.Perm (Fin m),∀ i,b (g i)=j (a i) := by
  classical
  obtain ⟨p,edge,_⟩:=degree_eq_one_iff_existsUnique_adj.mp tip
  let hub:=e.symm (.inl c)
  let parent:=e.symm (.inl p)
  have eh : e hub=.inl c:=e.apply_symm_apply _
  have ep : e parent=.inl p:=e.apply_symm_apply _
  have adj : G.Adj hub parent:=e.map_rel_iff.mp (by rw [eh,ep]; exact edge)
  have lens (i : Fin q) (z : Fin n) : G.dist (t i) (e.symm (.inl z))=H.dist (f i) z+1 := by
    let x:=t i
    let y:=e.symm (.inl z)
    obtain ⟨u,hu⟩:=(ht.connected x y).exists_walk_length_eq_dist
    obtain ⟨v,hv⟩:=((ht.connected x y).map e.toHom).exists_walk_length_eq_dist
    have dist : (GraftLeaves.graph H f).dist (e x) (e y)=G.dist x y :=
      le_antisymm (by simpa [hu] using SimpleGraph.dist_le (u.map e.toHom))
        (by simpa [hv] using SimpleGraph.dist_le (v.map e.symm.toHom))
    change G.dist x y=_
    rw [←dist,show e x=.inr i from mark i,show e y=.inl z from e.apply_symm_apply _,(GraftLeaves.geometry H f tree.connected).2]
    rfl
  have L : CubicReconstruct.labels t (side G hub parent)=(fiber f c)ᶜ := by
    ext i
    simp only [CubicReconstruct.labels,mem_filter,mem_univ,true_and,mem_compl,PeripheralCompletion.fiber]
    rw [mem_side,show G.dist (t i) hub=_ from lens i c,show G.dist (t i) parent=_ from lens i p]
    have h:=PendantGeometry.within H tree edge tip (f i)
    rw [mem_side] at h
    omega
  have cmp := labels_compl G ht t adj
  rw [L,compl_compl] at cmp
  have nc (i : Fin q) : t i ≠ hub := by
    intro he
    have bad := mark i
    rw [he,eh] at bad
    cases bad
  have star (i : Fin q) (hi : i ∈ fiber f c) : G.Adj hub (t i) := by
    apply e.map_rel_iff.mp
    rw [eh,mark]
    exact ((mem_filter.mp hi).2 : f i=c).symm
  have lens' (S : Finset (Fin q)) (hs : 2 ≤ S.card) :
      (tree_metric_hull G (S.image t)).card = size H f S := by
    simpa [NearestOneWord.observed,show S.card≠1 by omega,PuncturedTerminal.span] using
      UniquePeripheral.late G ht t H tree.connected f e mark S hs
  have almost : (tree_metric_hull H ((fiber f c)ᶜ.image f)).card + 1 = n := by
    have left := TerminalHubGeometry.hull_side G ht reg t hd adj
    have right := TerminalHubGeometry.hull_side G ht reg t hd adj.symm
    rw [L] at left
    rw [←cmp] at right
    have hr : hub ∈ tree_metric_hull G ((fiber f c).image t) := by
      rw [right]; exact top_mem G adj.symm
    have eq : side G parent hub = insert hub ((fiber f c).image t) := by
      rw [←right, ← (tree_metric_hull_insert_iff ht).mpr hr]
      apply PeripheralStar.centered G ht
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact star i hi
    have tot : v=n+q := by simpa using Fintype.card_congr e.toEquiv
    have notin : hub ∉ (fiber f c).image t := by
      intro h; obtain ⟨i,_,hi⟩ := mem_image.mp h; exact nc i hi
    have length := lens' _ enough
    rw [left,← side_compl G ht adj.symm,eq,card_compl,Fintype.card_fin,
      card_insert_of_notMem notin,card_image_of_injective _ t.injective] at length
    unfold size at length
    rw [card_compl,Fintype.card_fin] at length
    have bound := card_le_univ (fiber f c)
    rw [Fintype.card_fin] at bound
    have pn : 0 < n := Fin.pos c
    omega
  apply fixed_core_selected_star_exterior_reconstruction hv G ht t hd reg a b ha hb law
    hub parent adj nc (by rw [← cmp]; exact star) _ L
  intro S num obs
  have sn : 2 ≤ S.card := num ▸ enough
  rw [ClosedExterior.evaluate G t H tree f lens' S sn]
  rw [lens' S sn,lens' _ enough] at obs
  unfold size at obs
  have one : (tree_metric_hull H (S.image f)).card + 1 = n := by omega
  simp only [UniquePeripheral.complete H tree f c tip uniqueSize S (card_pos.mp (by omega)) num one]
