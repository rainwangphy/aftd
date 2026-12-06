import AFTD.Prelude
import AFTD.Kb.Tcs.UnequalCutSignedTipIncidenceSeparation
import AFTD.Kb.Tcs.FixedCoreNearestOneCrossingIncidenceObservations
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.LeafFirstStepDistance

/-!
# fixed_core_unequal_pair_nearest_one_rank

Topic: graphs   Node: b17154726e22

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

The original nearest-one two-time histogram has full invariant rank on every known reduced tree having an unequal terminal split whose crossing pairs can be recognized by their two-tip span.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace NearestCutRank
end NearestCutRank

set_option maxHeartbeats 550000 in
open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint NearestCutRank in
theorem fixed_core_unequal_pair_nearest_one_rank {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (red : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (c p : Fin v) (edge : G.Adj c p)
    (size : (labels t (side G p c)).card<(labels t (side G c p)).card)
    (P : ℕ → Prop) [DecidablePred P]
    (tag : ∀ S : Finset (Fin q),S.card=2 ∧ P (tree_metric_hull G (S.image t)).card ↔
      ∃ i∈labels t (side G c p),∃ j∈labels t (side G p c),S={i,j})
    (a : Fin v → ℚ) (invariant : ∀ (e : G ≃g G) x,a (e x)=a x)
    (support : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) :
    ∀ x,a x=0 := by
  classical
  let L:=labels t (side G c p); let R:=labels t (side G p c)
  have cmp : Lᶜ=R := labels_compl G ht t edge
  have ln := side_nonempty G ht t hd edge; have rn := side_nonempty G ht t hd edge.symm
  have dj : Disjoint L R := cmp ▸ disjoint_compl_right
  have cov : L∪R=univ := cmp ▸ sup_compl_eq_top
  have hL := hull_side G ht red t hd edge; have hR := hull_side G ht red t hd edge.symm
  have h1 : p∈tree_metric_hull G (L.image t) := hL ▸ top_mem G edge
  have h2 : c∈tree_metric_hull G (R.image t) := hR ▸ top_mem G edge.symm
  have far : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)) := by
    rw [hL,hR,←side_compl G ht edge]; exact disjoint_compl_right
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht edge (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hl (i : Fin q) := (hd (t i)).mpr ⟨i,rfl⟩
  have ex (i : Fin q) := (degree_eq_one_iff_existsUnique_adj.mp (hl i)).exists
  choose N hN using ex
  have hn (i) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun e => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ e,fun e => e ▸ hN i⟩
  let b:=fun i => a (N i)
  have inv (e : G ≃g G) (i j) (he : e (t i)=t j) : b i=b j := by
    have hadj := e.map_rel_iff.mpr (hN i)
    rw [he] at hadj
    have n := leaf_first_step_distance_unique_neighbor G _ _ (hl j) (hN j) _ hadj
    exact (invariant e (N i)).symm.trans (congrArg a n)
  let len:=NearestOneWord.observed G t
  let f (U : Finset (Fin q)):=(rootHull G p (U.image t)).card
  let g (W : Finset (Fin q)):=(rootHull G c (W.image t)).card
  have split_ (U) (hu : U∈subs L) (W) (hw : W∈subs R) : len (U∪W)=f U+g W := by
    have sz := card_union_of_disjoint (dj.mono (mem_subs.mp hu).2 (mem_subs.mp hw).2)
    have up := card_pos.mpr (mem_subs.mp hu).1; have wp := card_pos.mpr (mem_subs.mp hw).1
    have nn : (U∪W).card≠1 := by omega
    have hh := split_observation G ht t p c edge.symm L R h1 h2 far sep U W hu hw
        (SingleTipPlanted.emptyMap : Fin 0 → Fin v) 1
    change charge (SingleTipPlanted.emptyMap : Fin 0 → Fin v) 1 (tree_metric_hull G ((U∪W).image t))=_ at hh
    simpa [len,NearestOneWord.observed,nn,PuncturedTerminal.span,f,g,charge] using hh
  have obs := fixed_core_nearest_one_crossing_incidence_observations G ht t hl N hn a zero_ L R dj cov P tag
  obtain ⟨m,n⟩ := unequal_cut_signed_tip_incidence_separation L R dj ln rn size b len f g split_ obs.1 obs.2
  have left := reduced_core_planted_tip_incidence_rank G ht t hd red c p edge b inv m
  have right_ := reduced_core_planted_tip_incidence_rank G ht t hd red p c edge.symm b inv n
  intro x
  by_contra non
  obtain ⟨i,hi⟩ := support x non
  have mem : i∈L∪R := cov ▸ mem_univ i
  have z : b i=0 := (mem_union.mp mem).elim (left i) (right_ i)
  exact non ((congrArg a ((hn i x).mp hi)).trans z)
