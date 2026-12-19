import AFTD.Prelude
import AFTD.Kb.Tcs.SignedTerminalSubsetCrossingFirstMoment
import AFTD.Kb.Tcs.FixedCoreBalancedCutCrossingSubsetObservation
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.NestedSubsetIncidenceIntersectionRows
import AFTD.Kb.Tcs.FixedCoreLateHullEdgeSplitHistogram
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel

/-!
# fixed_core_nearest_one_ordered_two_cut_mass_observable

Topic: graphs   Node: 41851254a475

Provenance: helper lemma. Fixed-core leaf placement reconstruction, arXiv:2612.02091v1, Conjecture 4.4. The first derivative of the previously proved one-cut side law.

A signed distance-one two-time kernel annihilates the total terminal weight in the r-tip piece of every ordered two-edge cut grouped by its first retained capacity h, for 0<r<h.
-/

open Finset SimpleGraph OrientedTreeSide
namespace OrderedTipCuts
noncomputable def pairRows {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (t : Fin q ↪ Fin v) (b : Fin q → ℚ) (h r : ℕ) : ℚ := by
  classical
  let arcs := (univ : Finset (Fin v × Fin v)).filter (fun e => G.Adj e.1 e.2)
  let labels (e : Fin v × Fin v) := (univ : Finset (Fin q)).filter (fun i => t i∈side G e.1 e.2)
  exact ∑ e∈arcs,if (labels e).card=h then
    ∑ f∈arcs,if (labels e∩labels f).card=r then ∑ i∈labels e∩labels f,b i else 0 else 0
end OrderedTipCuts

open Finset SimpleGraph NearestOneWord SplitPairMass NestedCutWeights
namespace OrderedTipCuts

noncomputable def missingSize (v i u : ℕ) : ℚ :=
  ((v - (if i = 0 then 1 else u) : ℕ) : ℚ)

lemma sizeOfSide {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (S : Finset (Fin q)) (hs : S.Nonempty) :
    missingSize v (S.card-1) (observed G t S) =
      cover (EarlyEdgeDeck.arcs G) (EarlyEdgeDeck.tips G t) S := by
  classical
  unfold cover missingSize
  rw [EarlyEdgeDeck.missing G ht t S hs]
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have he : tree_metric_hull G {t i} = {t i} := by
      ext y
      rw [tree_metric_hull_mem]
      simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
      constructor
      · intro hy
        exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (t i) y = 0)).symm
      · rintro rfl; simp
    simp [he]
  · have hpos := card_pos.mpr hs
    simp [show S.card-1 ≠ 0 by omega,observed,h,PuncturedTerminal.span]

lemma rationalTests {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0)
    (F : Key → ℚ) :
    (∑ T : Finset (Fin q), ∑ S ∈ T.powerset,
      F (key G t T S) * mass (fun i => a (N i)) S) = 0 := by
  classical
  let K := (univ : Finset (Finset (Fin q) × Finset (Fin q))).image (fun z => key G t z.1 z.2)
  let b (i : Fin q) := a (N i)
  have row (z : Key) :
      (∑ T : Finset (Fin q), ∑ S ∈ T.powerset,
        if key G t T S = z then F z * mass b S else 0) = 0 := by
    rcases z with ⟨k,l,u,w⟩
    have hw := (cells G ht t hl N hn a k l u w).symm.trans (zero_ k l u w)
    have hh := congrArg (fun y : ℚ => F (k,l,u,w) * y) hw
    simp only [mul_sum,mul_ite,mul_zero] at hh
    exact hh
  have recover (T S : Finset (Fin q)) :
      F (key G t T S) * mass b S =
        ∑ z ∈ K, if key G t T S = z then F z * mass b S else 0 := by
    have inside : key G t T S ∈ K := mem_image.mpr ⟨(T,S),mem_univ _,rfl⟩
    rw [sum_ite_eq, if_pos inside]
  change (∑ T : Finset (Fin q), ∑ S ∈ T.powerset, F (key G t T S) * mass b S) = 0
  simp_rw [recover]
  simp_rw [sum_comm (t := K)]
  exact sum_eq_zero fun z _ => row z

end OrderedTipCuts

open OrderedTipCuts

open Finset SimpleGraph in
theorem fixed_core_nearest_one_ordered_two_cut_mass_observable
    {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0)
    (h r : ℕ) (pos : 0<r) (small : r<h) :
    OrderedTipCuts.pairRows G t (fun i => a (N i)) h r=0 := by
  classical
  let b (i : Fin q) := a (N i)
  let C := cover (EarlyEdgeDeck.arcs G) (EarlyEdgeDeck.tips G t)
  have hm (k l : ℕ) :
      (∑ T ∈ (univ : Finset (Fin q)).powersetCard (k+1+l),
        C T * ∑ S ∈ T.powersetCard (k+1), C S * mass b S) = 0 := by
    let F (z : Key) : ℚ := if z.1 = k ∧ z.2.1 = k+l then
      missingSize v z.2.1 z.2.2.2 * missingSize v z.1 z.2.2.1 else 0
    have test := rationalTests G ht t hl N hn a zero_ F
    have eT : (univ : Finset (Fin q)).powersetCard (k+1+l) =
        univ.filter (fun T : Finset (Fin q) => T.card = k+1+l) := by
      ext T
      simp [mem_powersetCard]
    rw [eT, sum_filter]
    refine Eq.trans ?_ test
    apply sum_congr rfl
    intro T _
    have eS : T.powersetCard (k+1) = T.powerset.filter (fun S => S.card = k+1) := by
      ext S
      simp [mem_powersetCard]
    by_cases ht' : T.card = k+1+l
    · rw [if_pos ht',eS,sum_filter,mul_sum]
      apply sum_congr rfl
      intro S hS
      by_cases hs : S.Nonempty
      · have sp := card_pos.mpr hs
        have tp := card_pos.mp (show 0 < T.card by omega)
        have cs : missingSize v (S.card-1) (observed G t S) = C S := sizeOfSide G ht t S hs
        have ct : missingSize v (T.card-1) (observed G t T) = C T := sizeOfSide G ht t T tp
        simp only [F,key,cs,ct]
        simp only [show T.card-1 = k+l by omega, and_true,
          show S.card-1 = k ↔ S.card = k+1 by omega, mul_ite,ite_mul,mul_zero,zero_mul,mul_assoc]
        rfl
      · simp [not_nonempty_iff_eq_empty.mp hs, mass]
    · rw [if_neg ht']
      symm
      apply sum_eq_zero
      intro S hS
      by_cases hs : S.Nonempty
      · have tp := card_pos.mpr (hs.mono (mem_powerset.mp hS))
        simp [F,key,show T.card-1 ≠ k+l by omega]
      · simp [not_nonempty_iff_eq_empty.mp hs, mass]
  exact nested_subset_incidence_intersection_rows (EarlyEdgeDeck.arcs G)
    (EarlyEdgeDeck.tips G t) b hm h r pos
