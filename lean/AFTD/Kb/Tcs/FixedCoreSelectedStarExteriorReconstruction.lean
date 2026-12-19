import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreFlatExtensionPrefixTests
import AFTD.Kb.Tcs.TreeMetricHullEqBiUnionCore
import AFTD.Kb.Tcs.FixedCoreSingleRecognizableSideReconstruction
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G

/-!
# fixed_core_selected_star_exterior_reconstruction

Topic: graphs   Node: c1d9ab726aad

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Conjecture 4.4 (OP-2803). Auxiliary result for identifying peripheral sibling groups.

In a reduced known tree let one edge separate a hub and its adjacent tips from the remaining terminals. If the alternating tight-extension sum selects the exterior terminal set among sets of its count and hull size, the full record law determines the placement up to automorphism and relabeling.
-/

open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric
  OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint RecoverableCut
namespace PeripheralStar
variable {v q m : ℕ}

theorem centered (G : SimpleGraph (Fin v)) (ht : G.IsTree) (c : Fin v)
    (U : Finset (Fin v)) (adj : ∀ x ∈ U, G.Adj c x) :
    rootHull G c U = insert c U := by
  apply Subset.antisymm _ (tree_metric_hull_extensive _ _)
  rw [tree_metric_hull_eq_biUnion_core G ht c _ (mem_insert_self ..)]
  intro y hy
  obtain ⟨x,hx,hm⟩ := mem_biUnion.mp hy
  have d := (core_interval_mem ..).mp hm
  have le : G.dist c x ≤ 1 := by
    rcases mem_insert.mp hx with rfl|h
    · simp
    · exact (dist_eq_one_iff_adj.mpr (adj _ h)).le
  rcases (show G.dist c y=0 ∨ G.dist y x=0 by omega) with e|e
  · rw [←ht.connected.dist_eq_zero_iff.mp e]; exact mem_insert_self ..
  · rw [ht.connected.dist_eq_zero_iff.mp e]; exact hx

theorem oneHull (G : SimpleGraph (Fin v)) (ht : G.IsTree) (x : Fin v) :
    tree_metric_hull G {x} = {x} := by
  simpa [rootHull] using centered G ht x ∅ (by simp)

theorem starHull (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x, G.degree x=1 ↔ ∃ i, t i=x)
    (c : Fin v) (S : Finset (Fin q)) (sn : S.Nonempty) (adj : ∀ i ∈ S, G.Adj c (t i)) :
    tree_metric_hull G (S.image t) = if S.card=1 then S.image t else insert c (S.image t) := by
  classical
  split
  · rename_i h; obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [image_singleton,oneHull G ht]
  · rename_i h
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by have := sn.card_pos; omega)
    have d := leaf_first_step_distance G ht.connected (t i) c (t j)
      ((hd _).mpr ⟨i,rfl⟩) (adj i hi).symm (t.injective.ne ne)
    have hc : c ∈ tree_metric_hull G (S.image t) := by
      refine tree_metric_hull_mem.mpr ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,?_⟩
      rw [d,dist_eq_one_iff_adj.mpr (adj i hi).symm]
    rw [← (tree_metric_hull_insert_iff ht).mpr hc]
    apply centered G ht
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact adj k hk

theorem cost (a : Fin m → Fin v) (H : Finset (Fin v)) :
    charge a 1 H = ∑ x ∈ H, paint a x := by
  classical
  simp [charge,paint,sum_add_distrib,sum_card_fiberwise_eq_card_filter]

theorem starCost (t : Fin q ↪ Fin v) (c : Fin v) (nc : ∀ i, t i ≠ c)
    (a : Fin m → Fin v) (S : Finset (Fin q)) :
    charge a 1 (insert c (S.image t)) = paint a c + ∑ i ∈ S, paint a (t i) := by
  have no : c ∉ S.image t := by
    intro h; obtain ⟨i,_,e⟩ := mem_image.mp h; exact nc _ e
  rw [cost,sum_insert no,sum_image t.injective.injOn]

theorem singles (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (S : Finset (Fin q)) (j : ℕ) :
    (∑ U ∈ subs S, if U.card=1 ∧ lengthOf 1 (obs G t a U)=j then (1:ℤ) else 0) =
      ((S.filter (fun i => paint a (t i)=j)).card : ℤ) := by
  classical
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply congrArg (Nat.cast : ℕ → ℤ)
  symm
  apply card_bij (fun i _ => {i})
  · intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_subs.mpr ⟨singleton_nonempty _, singleton_subset_iff.mpr mem⟩,
      card_singleton _, ?_⟩
    simpa only [lengthOf,obs,image_singleton,oneHull G ht,paint,charge] using eq
  · intro i _ j _ e; exact singleton_inj.mp e
  · intro U hu
    obtain ⟨sub,sz,eq⟩ := mem_filter.mp hu
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    refine ⟨i,mem_filter.mpr ⟨singleton_subset_iff.mp (mem_subs.mp sub).2,?_⟩,rfl⟩
    simpa only [lengthOf,obs,image_singleton,oneHull G ht,paint,charge] using eq

end PeripheralStar


namespace PeripheralStar
variable {v m q : ℕ}

theorem labelsMatch (t : Fin q ↪ Fin v) (a b : Fin m → Fin v)
    (L R : Finset (Fin q)) (cmp : Lᶜ=R)
    (hist : ∀ j : ℕ, (L.filter (fun i => paint a (t i)=j)).card =
      (L.filter (fun i => paint b (t i)=j)).card)
    (allHist : ∀ j : ℕ, (univ.filter (fun i => paint a (t i)=j)).card =
      (univ.filter (fun i => paint b (t i)=j)).card) :
    ∃ E : Equiv.Perm (Fin q), R.image E=R ∧ ∀ i ∈ R, paint a (t i)=paint b (t (E i)) := by
  classical
  let tag (u : Fin m → Fin v) (i : Fin q) := if i ∈ R then paint u (t i)+1 else 0
  have tag0 (u : Fin m → Fin v) : univ.filter (fun i => tag u i = 0) = Rᶜ := by
    ext; simp [tag]
  have tag1 (u : Fin m → Fin v) (j : ℕ) :
      univ.filter (fun i => tag u i = j+1) = R.filter (fun i => paint u (t i)=j) := by
    ext i; by_cases h : i ∈ R <;> simp [tag,h]
  have joint (u : Fin m → Fin v) (j : ℕ) :
      (univ.filter (fun i => paint u (t i)=j)).card =
        (L.filter (fun i => paint u (t i)=j)).card + (R.filter (fun i => paint u (t i)=j)).card := by
    have hd : Disjoint L R := cmp ▸ disjoint_compl_right
    have hu : L ∪ R = univ := cmp ▸ sup_compl_eq_top
    rw [← hu, filter_union, card_union_of_disjoint
      (hd.mono (filter_subset _ _) (filter_subset _ _))]
  obtain ⟨E,he⟩ := terminal_flag_histogram_relabel (tag a) (tag b) (by
    rintro (_|j)
    · rw [tag0,tag0]
    rw [tag1,tag1]
    have h := allHist j
    rw [joint,joint,hist j] at h
    exact Nat.add_left_cancel h)
  have good (i) (hi : i ∈ R) : E i ∈ R ∧ paint a (t i) = paint b (t (E i)) := by
    have hh := he i
    by_cases h : E i ∈ R
    · simp [tag,hi,h] at hh; exact ⟨h,hh.symm⟩
    · simp [tag,hi,h] at hh
  refine ⟨E, eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ E.injective]),
    fun i hi => (good i hi).2⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (good i hi).1

theorem starEqual (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x, G.degree x=1 ↔ ∃ i, t i=x)
    (a b : Fin m → Fin v) (R : Finset (Fin q)) (c : Fin v)
    (adj : ∀ i ∈ R, G.Adj c (t i)) (nc : ∀ i, t i ≠ c)
    (E : Equiv.Perm (Fin q)) (im : R.image E=R)
    (match_ : ∀ i ∈ R, paint a (t i)=paint b (t (E i)))
    (hR : c ∈ tree_metric_hull G (R.image t))
    (eq : charge a 1 (tree_metric_hull G (R.image t)) = charge b 1 (tree_metric_hull G (R.image t))) :
    pre 1 (obs G t a) R = pre 1 (obs G t b) R ∧ poly G t a 1 c R = poly G t b 1 c R := by
  classical
  have center (S : Finset (Fin q)) (hs : S ⊆ R) :
      rootHull G c (S.image t) = insert c (S.image t) := by
    apply centered G ht
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact adj i (hs hi)
  have tips (S : Finset (Fin q)) (hs : S ⊆ R) :
      (∑ i ∈ S,paint a (t i))=∑ i ∈ S.image E,paint b (t i) := by
    rw [sum_image E.injective.injOn]
    exact sum_congr rfl fun i hi => match_ i (hs hi)
  have mid : paint a c=paint b c := by
    have rooted : rootHull G c (R.image t) = tree_metric_hull G (R.image t) :=
      (tree_metric_hull_insert_iff ht).mpr hR
    rw [←rooted,center R (Subset.refl _),starCost t c nc,starCost t c nc,tips R (Subset.refl _),im] at eq
    exact Nat.add_right_cancel eq
  have trans_ {F J : Finset (Fin q) → Code}
      (eqs : ∀ S ∈ subs R, F S=J (S.image E)) :
      (∑ S ∈ subs R,F S)=∑ S ∈ subs R,J S := by
    apply sum_bij (fun S _ => S.image E)
    · intro S h
      exact mem_subs.mpr ⟨(mem_subs.mp h).1.image _, im ▸ image_subset_image (mem_subs.mp h).2⟩
    · intro S _ T _ h
      have h' : S.map E.toEmbedding = T.map E.toEmbedding := by simpa [map_eq_image] using h
      exact Finset.map_inj.mp h'
    · intro S h
      have g := mem_powerset.mpr (mem_subs.mp h).2
      rw [←im,powerset_image,mem_image] at g
      obtain ⟨U,hu,rfl⟩ := g
      exact ⟨U,mem_subs.mpr ⟨by simpa using (mem_subs.mp h).1,mem_powerset.mp hu⟩,rfl⟩
    · exact eqs
  have sub (S : Finset (Fin q)) (hs : S ⊆ R) : S.image E ⊆ R :=
    im ▸ image_subset_image hs
  constructor
  · unfold pre
    apply trans_
    intro S h
    obtain ⟨sn,hs⟩ := mem_subs.mp h
    rw [card_image_of_injective _ E.injective]
    change term _ (charge a 1 (tree_metric_hull G (S.image t))) =
      term _ (charge b 1 (tree_metric_hull G ((S.image E).image t)))
    rw [starHull G ht t hd c S sn (fun i hi => adj i (hs hi)),
        starHull G ht t hd c _ (sn.image E) (fun i hi => adj i (sub S hs hi)),
        card_image_of_injective _ E.injective]
    split
    · rw [cost,cost,sum_image t.injective.injOn,sum_image t.injective.injOn,tips S hs]
    · rw [starCost t c nc,starCost t c nc,mid,tips S hs]
  · unfold poly
    apply trans_
    intro S h
    have hs := (mem_subs.mp h).2
    rw [card_image_of_injective _ E.injective,center S hs,center _ (sub S hs),
      starCost t c nc,starCost t c nc,mid,tips S hs]

end PeripheralStar

open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric
  OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint RecoverableCut
  ClosedExterior PeripheralStar in
theorem fixed_core_selected_star_exterior_reconstruction {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (c p : Fin v) (edge : G.Adj c p) (nc : ∀ i, t i ≠ c)
    (star : ∀ i ∈ labels t (side G p c), G.Adj c (t i))
    (L : Finset (Fin q)) (leftSide : labels t (side G c p)=L)
    (cert : ∀ T : Finset (Fin q), T.card = L.card →
      (tree_metric_hull G (T.image t)).card = (tree_metric_hull G (L.image t)).card →
      sel G t T = if T = L then 1 else 0) :
    ∃ j : G ≃g G,∃ g : Equiv.Perm (Fin m),∀ i,b (g i)=j (a i) := by
  classical
  subst L
  let L := labels t (side G c p)
  let R := labels t (side G p c)
  have cmp : Lᶜ=R := labels_compl G ht t edge
  have ln := side_nonempty G ht t hd edge
  have rn := side_nonempty G ht t hd edge.symm
  have ld : Disjoint L R := cmp ▸ disjoint_compl_right
  have lu : L∪R=univ := cmp ▸ sup_compl_eq_top
  have hL := hull_side G ht reg t hd edge
  have hR := hull_side G ht reg t hd edge.symm
  have h1 : p∈tree_metric_hull G (L.image t) := hL ▸ top_mem G edge
  have h2 : c∈tree_metric_hull G (R.image t) := hR ▸ top_mem G edge.symm
  have dis : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)) := by
    rw [hL,hR,←side_compl G ht edge]
    exact disjoint_compl_right
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht edge (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have allcert : ∀ T : Finset (Fin q), T.card = (univ : Finset (Fin q)).card →
      (tree_metric_hull G (T.image t)).card = (tree_metric_hull G (univ.image t)).card →
      sel G t T = if T = univ then 1 else 0 := by
    intro T ht' _
    have eq : T = univ := eq_of_subset_of_card_le (subset_univ _) ht'.ge
    subst T
    have huu : univ.filter (fun U : Finset (Fin q) => univ ⊆ U) = {univ} := by
      ext U; simp [univ_subset_iff]
    unfold sel
    rw [huu]; simp
  have atL := fixed_core_flat_extension_prefix_tests hv G ht t hd a b ha hb law L cert (D:=ℤ)
  have full := fixed_core_flat_extension_prefix_tests hv G ht t hd a b ha hb law univ allcert (D:=ℤ)
  have hist (U : Finset (Fin q))
      (test : ∀ F : ℕ → ℕ × ℕ → ℤ, (∑ S ∈ subs U,F S.card (obs G t a S)) =
        ∑ S ∈ subs U,F S.card (obs G t b S)) (j : ℕ) :
      (U.filter fun i => paint a (t i)=j).card=(U.filter fun i => paint b (t i)=j).card := by
    have k := test (fun r z => if r=1 ∧ lengthOf 1 z=j then 1 else 0)
    rw [singles G ht, singles G ht] at k
    exact_mod_cast k
  obtain ⟨E,im,hE⟩ := labelsMatch t a b L R cmp (hist L atL) (hist univ full)
  have leftCost : charge a 1 (tree_metric_hull G (L.image t)) =
      charge b 1 (tree_metric_hull G (L.image t)) := by
    have one (z : Fin m → Fin v) : (∑ S ∈ subs L, if S.card=L.card then
        (lengthOf 1 (obs G t z S) : ℤ) else 0) = (charge z 1 (tree_metric_hull G (L.image t)) : ℤ) := by
      rw [sum_eq_single L]
      · rw [if_pos rfl]; rfl
      · intro S hs ne
        exact if_neg (fun eq => ne (eq_of_subset_of_card_le (mem_subs.mp hs).2 eq.ge))
      · exact fun no => False.elim (no (mem_subs.mpr ⟨ln,Subset.refl _⟩))
    have hh := atL (fun r z => if r=L.card then (lengthOf 1 z : ℤ) else 0)
    rw [one,one] at hh
    exact_mod_cast hh
  have rightCost : charge a 1 (tree_metric_hull G (R.image t)) =
      charge b 1 (tree_metric_hull G (R.image t)) := by
    have union : tree_metric_hull G (L.image t) ∪ tree_metric_hull G (R.image t) = univ := by
      rw [hL,hR,←side_compl G ht edge]; exact sup_compl_eq_top
    have he : charge a 1 univ = charge b 1 univ := by simp [charge]
    rw [←union,charge_union _ _ _ _ dis,charge_union _ _ _ _ dis,leftCost] at he
    exact Nat.add_left_cancel he
  obtain ⟨preR,right_⟩ := starEqual G ht t hd a b R c star nc E im hE h2 rightCost
  have preL : pre 1 (obs G t a) L = pre 1 (obs G t b) L :=
    fixed_core_flat_extension_prefix_tests hv G ht t hd a b ha hb law L cert
      (fun k z => term k (lengthOf 1 z))
  have total : pre 1 (obs G t a) univ = pre 1 (obs G t b) univ :=
    fixed_core_flat_extension_prefix_tests hv G ht t hd a b ha hb law univ allcert
      (fun k z => term k (lengthOf 1 z))
  have ea := edge_products G ht t p c edge.symm L R ln rn ld lu h1 h2 dis sep a 1
  have eb := edge_products G ht t p c edge.symm L R ln rn ld lu h1 h2 dis sep b 1
  rw [ea.1,eb.1,preL,preR,right_] at total
  have nz : poly G t b 1 c R≠0 := by
    intro z
    have deg := PlantedSpan.degree G t b 1 c R
    simp only [PlantedSpan.code,z,add_zero,Polynomial.natDegree_one] at deg
    exact (card_pos.mpr rn).ne' deg.symm
  exact matched_edge G ht t hd reg a b p c p c edge edge (mul_right_cancel₀ nz (add_left_cancel total)) right_
