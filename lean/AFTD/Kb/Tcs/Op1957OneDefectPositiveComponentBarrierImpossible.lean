import AFTD.Prelude
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.BoundaryFiveOddBlocksOneDefectUniformCountImpossible
import AFTD.Kb.Tcs.FourBlockAnticompleteShoresSeparatorBound
import AFTD.Kb.Tcs.FactorcriticalAnticompleteOddGroupsBound
import AFTD.Kb.Tcs.OddGroupsSingleNonBlockComponentCount
import AFTD.Kb.Tcs.PairwiseDisjointNonemptyGroupsCardBound
import AFTD.Kb.Tcs.BoundaryFiveOddBlocksOneDefectComponentBarrierImpossible

/-!
# op1957_one_defect_positive_component_barrier_impossible

Topic: graphs   Node: c135bb7a3b8e

Provenance: helper lemma. OP-1957 one-defect positive-barrier reduction

Under the displayed five-by-odd partition, degree, separator, factor-criticality and one-defect assumptions, a forced cross-edge decomposition with a positive barrier cannot have at most two A vertices on the first endpoint shore.
-/

theorem op1957_one_defect_positive_component_barrier_impossible
    {ι : Type*} [DecidableEq ι] (k c : ℕ) (hc : 7 ≤ c) (hcodd : Odd c) (hkc : c ≤ k)
    (G : SimpleGraph (Fin (4*k))) [DecidableRel G.Adj]
    (A B C D : Finset (Fin (4*k)))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hcover : A ∪ B ∪ C ∪ D = Finset.univ)
    (hA : A.card = 5) (hC : C.card = c)
    (hsizeAB : A.card+B.card=2*k) (hsizeCD : C.card+D.card=2*k)
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hnoCD : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (hcritB : is_k_factor_critical (G.induce {v | v ∈ B}) 1)
    (hdegree : ∀ v, 2*k+2 ≤ (G.neighborFinset v).card)
    (hsep : ∀ X U V : Finset (Fin (4*k)), U.Nonempty → V.Nonempty →
      Disjoint X U → Disjoint X V → Disjoint U V → X ∪ U ∪ V = Finset.univ →
      (∀ u ∈ U, ∀ v ∈ V, ¬ G.Adj u v) → 2*k ≤ X.card)
    (x y : Fin (4*k)) (hx : x ∈ A) (hy : y ∈ C) (hxy : G.Adj x y)
    (hdefect : (C.filter (fun w => ¬ G.Adj x w)).card ≤ 1)
    (X Y S : Finset (Fin (4*k))) (I : Finset ι) (T : ι → Finset (Fin (4*k)))
    (hxX : x ∈ X) (hyY : y ∈ Y) (hXY : Disjoint X Y)
    (hXS : Disjoint X S) (hYS : Disjoint Y S)
    (hXT : ∀ i ∈ I, Disjoint X (T i)) (hYT : ∀ i ∈ I, Disjoint Y (T i))
    (hST : ∀ i ∈ I, Disjoint S (T i))
    (hTT : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j))
    (hoddX : Odd X.card) (hoddY : Odd Y.card) (hoddT : ∀ i ∈ I, Odd (T i).card)
    (hS : S.card = I.card) (hres : (X ∪ Y ∪ I.biUnion T ∪ S).card = 2*k)
    (hcrossXY : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v → u = x ∧ v = y)
    (hcrossXT : ∀ i ∈ I, ∀ u ∈ X, ∀ v ∈ T i, ¬ G.Adj u v)
    (hcrossYT : ∀ i ∈ I, ∀ u ∈ Y, ∀ v ∈ T i, ¬ G.Adj u v)
    (hcrossTT : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ T i, ∀ v ∈ T j, ¬ G.Adj u v)
    (hbad : (X ∩ A).card ≤ 2) (hpos : 1 ≤ I.card) : False := by
  exact boundary_five_odd_blocks_one_defect_component_barrier_impossible
    k c (by omega) hcodd hkc G A B C D
    hAB hAC hAD hBC hBD hCD hcover hA hC hsizeAB hsizeCD hnoAB hnoCD
    hcritB hdegree hsep x y hx hy hxy hdefect X Y S I T
    hxX hyY hXY hXS hYS hXT hYT hST hTT hoddX hoddY hoddT hS hres
    hcrossXY hcrossXT hcrossYT hcrossTT hbad
