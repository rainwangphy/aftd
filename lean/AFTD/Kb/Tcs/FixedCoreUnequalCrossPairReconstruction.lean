import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.UnequalCutPlantedProductRecovery
import AFTD.Kb.Tcs.FixedCoreCrossPairDerivativeObservation
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_unequal_cross_pair_reconstruction

Topic: graphs   Node: 2f43c1b046ad

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For a known reduced unit tree with an unequal edge split whose crossing tip pairs can be recognized from their unweighted pair distance, the full original law reconstructs arbitrary attachment counts up to graph automorphism.
-/

open Finset SimpleGraph Polynomial SaturatedSide RecoverableCut CutObservable RecognizedSeed TerminalNestedLaw
open OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint SaturatedCutMetric
namespace CrossPairDecoder

private theorem term_deg (n w : ℕ) : (term n w).natDegree=n := by
  have h : ((X : Code)-1).natDegree=1 := by simpa using natDegree_X_sub_C (1 : ℚ[X])
  simp only [term,natDegree_mul_C (pow_ne_zero w X_ne_zero),natDegree_pow,h,mul_one]

private theorem leading (n w : ℕ) : (term n w).coeff n=(X : ℚ[X])^w := by
  conv_lhs => arg 2; rw [←term_deg n w]
  rw [coeff_natDegree]
  simp only [term,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C]
  have h : (((X : Code)-1)).Monic := by simpa using monic_X_sub_C (1 : ℚ[X])
  rw [h,one_pow,one_mul]

private theorem subset_top {q} (S : Finset (Fin q)) (w : Finset (Fin q) → ℕ) (ne : S.Nonempty) :
    (∑ T∈subs S,term T.card (w T)).natDegree=S.card ∧
      (∑ T∈subs S,term T.card (w T)).coeff S.card=(X : ℚ[X])^(w S) := by
  have top : (∑ T∈subs S,term T.card (w T)).coeff S.card=(X : ℚ[X])^(w S) := by
    rw [finsetSum_coeff,sum_eq_single S,leading]
    · intro U h na
      apply coeff_eq_zero_of_natDegree_lt
      rw [term_deg]
      exact card_lt_card (ssubset_of_subset_of_ne (mem_subs.mp h).2 na)
    · exact fun no => (no (mem_subs.mpr ⟨ne,Subset.rfl⟩)).elim
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ (top ▸ pow_ne_zero _ X_ne_zero),top⟩
  exact natDegree_sum_le_of_forall_le _ _ (fun U h => (term_deg _ _) ▸ card_le_card (mem_subs.mp h).2)

private theorem zero_at {q} (S : Finset (Fin q)) (w : Finset (Fin q) → ℕ) :
    (∑ T∈subs S,term T.card (w T)).eval 1=0 := by
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro T h
  simp [term,zero_pow (card_pos.mpr (mem_subs.mp h).1).ne']
end CrossPairDecoder

set_option maxHeartbeats 700000 in
open Finset SimpleGraph Polynomial SaturatedSide RecoverableCut CutObservable RecognizedSeed TerminalNestedLaw OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint SaturatedCutMetric CrossPairDecoder in
theorem fixed_core_unequal_cross_pair_reconstruction {v m q : ℕ} (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (c p : Fin v) (edge : G.Adj c p)
    (size : (labels t (side G p c)).card<(labels t (side G c p)).card)
    (P : ℕ → Prop) [DecidablePred P]
    (tag : ∀ S : Finset (Fin q),S.card=2 ∧ P (tree_metric_hull G (S.image t)).card ↔
      ∃ i∈labels t (side G c p),∃ j∈labels t (side G p c),S={i,j}) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  let L := labels t (side G c p)
  let R := labels t (side G p c)
  have cmp : Lᶜ=R := labels_compl G ht t edge
  have ln := side_nonempty G ht t henum edge
  have rn := side_nonempty G ht t henum edge.symm
  have ld : Disjoint L R := cmp ▸ disjoint_compl_right
  have lu : L∪R=univ := cmp ▸ sup_compl_eq_top
  have hL := hull_side G ht reg t henum edge
  have hR := hull_side G ht reg t henum edge.symm
  have h1 : p∈tree_metric_hull G (L.image t) := hL ▸ top_mem G edge
  have h2 : c∈tree_metric_hull G (R.image t) := hR ▸ top_mem G edge.symm
  have hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)) := by
    rw [hL,hR,←side_compl G ht edge]; exact disjoint_compl_right
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht edge (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have deriv := fixed_core_cross_pair_derivative_observation hv G ht t henum a b ha hb hlaw p c edge.symm L R ld lu h1 h2 hd sep P tag 1
  let A (u : Fin m → Fin v) := poly G t u 1 p L
  let B (u : Fin m → Fin v) := poly G t u 1 c R
  let N (u : Fin m → Fin v) := pre 1 (obs G t u) L
  let T (u : Fin m → Fin v) := pre 1 (obs G t u) R
  have laws := saturated_side_polynomial_observations hv G ht t henum a b ha hb hlaw 1
  have un (u : Fin m → Fin v) : families (obs G t u) (fun k _ => k=q)={univ} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hh; apply eq_univ_of_card; simpa using hh.2
    · rintro rfl; exact ⟨ln.mono (subset_univ _),by simp⟩
  have total := (laws (fun k _ => k=q)).1
  rw [un,un,sum_singleton,sum_singleton] at total
  have decomp (u : Fin m → Fin v) := (edge_products G ht t p c edge.symm L R ln rn ld lu h1 h2 hd sep u 1).1
  rw [decomp,decomp] at total
  change N a+T a+A a*B a=N b+T b+A b*B b at total
  have ad (u) : (A u).natDegree=L.card := (subset_top L _ ln).1
  have bd (u) : (B u).natDegree=R.card := (subset_top R _ rn).1
  have nd (u) : (N u).natDegree=L.card := (subset_top L _ ln).1
  have td (u) : (T u).natDegree=R.card := (subset_top R _ rn).1
  have order : R.card<L.card := size
  have small (u) : (N u+T u).natDegree≤L.card := (natDegree_add_le ..).trans (max_le (nd _).le ((td _).trans_le order.le))
  have eqn : A a*B a-A b*B b=(N b+T b)-(N a+T a) := by linear_combination total
  have low : (A a*B a-A b*B b).natDegree≤L.card := by
    rw [eqn]; exact (natDegree_sub_le ..).trans (max_le (small _) (small _))
  have ⟨hm,hc⟩ := unequal_cut_planted_product_recovery (A a) (B a) (A b) (B b) R.card L.card
    (card_pos.mpr rn) order (ad _) (bd _) (ad _) (bd _)
    (zero_at L _) (zero_at R _) (zero_at L _) (zero_at R _) low deriv
  have calib (u) : (A u).leadingCoeff=(N u).coeff L.card := by
    have aa := (subset_top L (fun U => charge u 1 (rootHull G p (U.image t))) ln).2
    have nn := (subset_top L (fun U => lengthOf 1 (obs G t u U)) ln).2
    rw [←coeff_natDegree,ad]
    change (∑ U∈subs L,term U.card (charge u 1 (rootHull G p (U.image t)))).coeff L.card=_
    rw [aa]
    change _=(∑ U∈subs L,term U.card (lengthOf 1 (obs G t u U))).coeff L.card
    have root_ : rootHull G p (L.image t)=tree_metric_hull G (L.image t) := (tree_metric_hull_insert_iff ht).mpr h1
    rw [nn,root_]
    rfl
  have noR u : (T u).coeff L.card=0 := coeff_eq_zero_of_natDegree_lt ((td _).trans_lt order)
  rw [hm] at total
  have nt : N a+T a=N b+T b := add_right_cancel total
  have nc := congrArg (fun z : Code => z.coeff L.card) nt
  simp only [coeff_add,noR,add_zero] at nc
  have lead : (A a).leadingCoeff=(A b).leadingCoeff := (calib _).trans (nc.trans (calib _).symm)
  have nz : A b≠0 := fun eq => by have h := ad b; rw [eq,natDegree_zero] at h; exact (card_pos.mpr ln).ne' h.symm
  rw [lead] at hc
  have left_ := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)) hc
  rw [left_] at hm
  exact matched_edge G ht t henum reg a b p c p c edge edge left_ (mul_left_cancel₀ nz hm)
