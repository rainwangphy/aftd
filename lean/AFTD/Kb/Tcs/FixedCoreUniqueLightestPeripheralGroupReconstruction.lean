import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalGraftMetricHullExactDecomposition
import AFTD.Kb.Tcs.FixedCoreSingleRecognizableSideReconstruction
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.G

/-!
# fixed_core_unique_lightest_peripheral_group_reconstruction

Topic: graphs   Node: db06e0b85443

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

Conjecture 4.4 holds on a reduced known tree with a unique smallest peripheral group of sibling tips after trimming, provided at least two other tips remain. The attachment counts can vary at every vertex and may vanish in the interior. The internal valences can be mixed.
-/

open Finset SimpleGraph
namespace PeripheralCompletion
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
def fiber (f : I → V) (c : V) : Finset I := univ.filter (fun i => f i=c)
noncomputable def size (G : SimpleGraph V) (f : I → V) (S : Finset I) :=
  (tree_metric_hull G (S.image f)).card+S.card
end PeripheralCompletion

open PeripheralCompletion Finset SimpleGraph in
theorem unique_lightest_peripheral_group_recognized_after_trimming
    {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (f : I → V) (c : V)
    (tip : G.degree c=1) (enough : 2≤(fiber f c)ᶜ.card)
    (least : ∀ y,G.degree y=1 → y≠c → (fiber f c).card<(fiber f y).card) (S : Finset I) :
    S.card-1=(fiber f c)ᶜ.card-1 ∧ size G f S=size G f (fiber f c)ᶜ ↔ S=(fiber f c)ᶜ := by
  classical
  let B:=fiber f c
  constructor
  · rintro ⟨num,obs⟩
    have count : S.card=Bᶜ.card := by dsimp only [B]; omega
    have omitted : c∉(Bᶜ.image f) := by
      rintro h; obtain ⟨i,hi,e⟩:=mem_image.mp h
      exact (mem_compl.mp hi) (by simp [B,fiber,e])
    have away : c∉tree_metric_hull G (Bᶜ.image f) := fun h => omitted ((tree_metric_hull_terminal_iff ht _ tip).mp h)
    have bad : tree_metric_hull G (S.image f)≠univ := by
      intro eq
      have cs:=congrArg Finset.card eq
      change (tree_metric_hull G (S.image f)).card+S.card=(tree_metric_hull G (Bᶜ.image f)).card+Bᶜ.card at obs
      have all : tree_metric_hull G (Bᶜ.image f)=univ := by
        apply Finset.eq_univ_of_card
        simp only [card_univ] at cs
        omega
      exact away (all ▸ mem_univ c)
    have pos:S.Nonempty:=card_pos.mp (by change 2≤Bᶜ.card at enough; omega)
    have miss : ∃ y,G.degree y=1 ∧ y∉S.image f := by
      by_contra! h
      exact bad (tree_metric_hull_of_all_terminals ht (pos.image f) h)
    obtain ⟨y,hy,miss⟩:=miss
    have sub : fiber f y⊆Sᶜ := by
      intro i hi
      have e:f i=y:=(mem_filter.mp hi).2
      exact mem_compl.mpr (fun h => miss (e ▸ mem_image_of_mem f h))
    have eqSize:Sᶜ.card=B.card:=by rw [card_compl,count,card_compl]; have := card_le_univ B; omega
    have yc : y=c := by
      by_contra n
      have small:=least y hy n
      have le:=card_le_card sub
      rw [eqSize] at le
      exact (not_lt_of_ge le) small
    subst y
    have eq : B=Sᶜ:=eq_of_subset_of_card_le sub eqSize.le
    simpa using congrArg (fun x : Finset I => xᶜ) eq.symm
  · rintro rfl; simp

open Finset SimpleGraph NearestOneWord GraftLeaves PeripheralCompletion
namespace LightestHub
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
end LightestHub

open Finset SimpleGraph PeripheralCompletion OrientedTreeSide in
theorem fixed_core_unique_lightest_peripheral_group_reconstruction {v n m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (tree : H.IsTree)
    (f : Fin q → Fin n) (e : G ≃g GraftLeaves.graph H f) (mark : ∀ i,e (t i)=.inr i)
    (c : Fin n) (tip : H.degree c=1) (enough : 2≤(fiber f c)ᶜ.card)
    (least : ∀ y,H.degree y=1 → y≠c → (fiber f c).card<(fiber f y).card)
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
    simp only [CubicReconstruct.labels,mem_filter,mem_univ,true_and,mem_compl,fiber]
    rw [mem_side,show G.dist (t i) hub=_ from lens i c,show G.dist (t i) parent=_ from lens i p]
    have h:=PendantGeometry.within H tree edge tip (f i)
    rw [mem_side] at h
    omega
  apply fixed_core_single_recognizable_side_reconstruction hv G ht t hd reg a b ha hb law hub parent adj
    (fun k w => k=(fiber f c)ᶜ.card ∧ w=(tree_metric_hull G ((fiber f c)ᶜ.image t)).card)
  intro S _
  rw [L]
  constructor
  · rintro ⟨num,obs⟩
    have sz:2≤S.card:=num ▸ enough
    have recov (U : Finset (Fin q)) (h : 2≤U.card) :
        (tree_metric_hull G (U.image t)).card=size H f U := by
      simpa [NearestOneWord.observed,show U.card≠1 by omega,PuncturedTerminal.span] using
        LightestHub.late G ht t H tree.connected f e mark U h
    rw [recov S sz,recov _ enough] at obs
    exact (unique_lightest_peripheral_group_recognized_after_trimming H tree f c tip enough least S).mp ⟨congrArg (fun k => k-1) num,obs⟩
  · rintro rfl; simp
