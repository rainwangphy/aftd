import AFTD.Prelude
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Code

/-!
# fixed_core_recognizable_cut_rooted_polynomial_pair

Topic: graphs   Node: 22d7e0c86d8e

Provenance: helper lemma. Terminal mass flags of the original fixed-core law, arXiv:2612.02091v1 Corollary 4.6, in the reconstruction question of Conjecture 4.4.

For two terminal-covering placements on the same finite core tree having identical full length-record laws, suppose the terminal sets on the two sides of an edge form exactly the sets recognized by a given terminal-count and hull-size predicate. Assume their full hulls are disjoint, contain their respective cut endpoints, and cross distances go through the edge. The two polynomials of nonempty terminal subsets rooted on those two sides, charging M per visited site plus its attachment count, agree as an unordered pair between the placements.
-/

open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric

namespace RecoverableCut

private theorem partition_parts {I : Type*} [DecidableEq I] {L R U W : Finset I}
    (hd : Disjoint L R) (hu : U⊆L) (hw : W⊆R) :
    (U∪W)∩L=U ∧ (U∪W)∩R=W := by
  constructor <;> ext x <;> simp only [mem_inter,mem_union]
  · constructor
    · rintro ⟨hx|hx,hL⟩
      · exact hx
      · exact (disjoint_left.mp hd hL (hw hx)).elim
    · exact fun hx => ⟨Or.inl hx,hu hx⟩
  · constructor
    · rintro ⟨hx|hx,hR⟩
      · exact (disjoint_left.mp hd (hu hx) hR).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx,hw hx⟩

private theorem join_parts {I : Type*} [DecidableEq I] {L R T : Finset I}
    (h : T⊆L∪R) : T∩L ∪ T∩R=T := by
  rw [←inter_union_distrib_left,inter_eq_left.mpr h]

private theorem union_sum {I A : Type*} [DecidableEq I] [AddCommMonoid A] (L R : Finset I)
    (hd : Disjoint L R) (f : Finset I → A) :
    (∑ T ∈ (L∪R).powerset,f T)=∑ U ∈ L.powerset,∑ W ∈ R.powerset,f (U∪W) := by
  classical
  rw [←sum_product']
  apply sum_bij' (fun T _ => (T∩L,T∩R)) (fun p _ => p.1∪p.2)
  · exact fun T _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2))
  · exact fun T hT => join_parts (mem_powerset.mp hT)
  · intro p hp
    have h := partition_parts hd (mem_powerset.mp (mem_product.mp hp).1) (mem_powerset.mp (mem_product.mp hp).2)
    exact Prod.ext h.1 h.2
  · exact fun T hT => congrArg f (join_parts (mem_powerset.mp hT)).symm

private theorem pieces {q : ℕ} (S : Finset (Fin q)) (f : Finset (Fin q) → Code) :
    (∑ T ∈ S.powerset,f T)=(∑ T ∈ subs S,f T)+f ∅ :=
  (sum_erase_add _ _ (mem_powerset.mpr (empty_subset S))).symm

theorem cross_sum {q : ℕ} (L R : Finset (Fin q)) (hd : Disjoint L R)
    (f g h : Finset (Fin q) → Code)
    (cross : ∀ U∈subs L,∀ W∈subs R,f (U∪W)=g U*h W) :
    (∑ T ∈ subs (L∪R),f T) =
      (∑ T ∈ subs L,f T)+(∑ T ∈ subs R,f T)+(∑ U ∈ subs L,g U)*(∑ W ∈ subs R,h W) := by
  classical
  have hh := union_sum L R hd f
  rw [pieces (L∪R),pieces L] at hh
  have inn (U) (hU : U∈subs L) :
      (∑ W ∈ R.powerset,f (U∪W))=g U*(∑ W ∈ subs R,h W) + f U := by
    rw [pieces,sum_congr rfl (cross U hU),mul_sum,union_empty]
  rw [sum_congr rfl inn,sum_add_distrib,←sum_mul] at hh
  simp only [empty_union] at hh
  rw [pieces R] at hh
  linear_combination hh

theorem post_extend {q : ℕ} (L R : Finset (Fin q)) (hd : Disjoint L R) (htot : L∪R=univ)
    (M : ℕ) (O : Finset (Fin q) → ℕ × ℕ) (w : Finset (Fin q) → ℕ)
    (he : ∀ T∈subs R,lengthOf M (O (L∪T))=lengthOf M (O L)+w T) :
    post M O L=∑ T ∈ subs R,term T.card (w T) := by
  classical
  symm
  apply sum_bij' (fun T _ => L∪T) (fun S _ => S∩R)
  · intro T hT
    obtain ⟨hT1,hT2⟩ := mem_subs.mp hT
    apply mem_supers.mpr
    refine ⟨subset_union_left,?_⟩
    intro e
    obtain ⟨x,hx⟩ := hT1
    have hL : x∈L := e ▸ mem_union_right L hx
    exact disjoint_left.mp hd hL (hT2 hx)
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_supers.mp hS
    have j := join_parts (L := L) (R := R) (T := S) (by rw [htot]; exact subset_univ _)
    rw [inter_eq_right.mpr h1] at j
    apply mem_subs.mpr
    refine ⟨nonempty_iff_ne_empty.mpr ?_,inter_subset_right⟩
    intro h
    rw [h,union_empty] at j
    exact h2 j
  · exact fun T hT => (partition_parts hd (Subset.rfl : L⊆L) (mem_subs.mp hT).2).2
  · intro S hS
    have j := join_parts (L := L) (R := R) (T := S) (by rw [htot]; exact subset_univ _)
    rwa [inter_eq_right.mpr (mem_supers.mp hS).1] at j
  · intro T hT
    have dj := hd.mono_right (mem_subs.mp hT).2
    rw [he T hT,card_union_of_disjoint dj]
    simp

noncomputable def poly {v m q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (p : Fin v) (L : Finset (Fin q)) : Code :=
  ∑ U ∈ subs L,term U.card (charge a M (rootHull G p (U.image t)))

theorem split_observation {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (p h : Fin v) (edge : G.Adj p h) (L R : Finset (Fin q))
    (hp : p∈tree_metric_hull G (L.image t)) (hh : h∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist h (t j))
    (U W : Finset (Fin q)) (hu : U∈subs L) (hw : W∈subs R) (a : Fin m → Fin v) (M : ℕ) :
    lengthOf M (obs G t a (U∪W)) =
      charge a M (rootHull G p (U.image t))+charge a M (rootHull G h (W.image t)) := by
  classical
  change charge a M (tree_metric_hull G ((U∪W).image t))=_
  rw [image_union]
  apply tree_edge_separated_rooted_span_charge G ht p h edge _ _ hp hh hd
  · rintro _ hx _ hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact sep i hi j hj
  · exact (mem_subs.mp hu).1.image _
  · exact (mem_subs.mp hw).1.image _
  · exact image_subset_image (mem_subs.mp hu).2
  · exact image_subset_image (mem_subs.mp hw).2

theorem edge_products {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (p h : Fin v) (edge : G.Adj p h) (L R : Finset (Fin q))
    (ln : L.Nonempty) (rn : R.Nonempty) (ld : Disjoint L R) (lu : L∪R=univ)
    (hp : p∈tree_metric_hull G (L.image t)) (hh : h∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist h (t j))
    (a : Fin m → Fin v) (M : ℕ) :
    let O := obs G t a
    pre M O univ = pre M O L+pre M O R+poly G t a M p L*poly G t a M h R ∧
    post M O L=poly G t a M h R ∧ post M O R=poly G t a M p L := by
  classical
  let O := obs G t a
  have split := split_observation (m := m) G ht t p h edge L R hp hh hd sep
  have eL : rootHull G p (L.image t)=tree_metric_hull G (L.image t) := (tree_metric_hull_insert_iff ht).mpr hp
  have eR : rootHull G h (R.image t)=tree_metric_hull G (R.image t) := (tree_metric_hull_insert_iff ht).mpr hh
  constructor
  · rw [←lu]
    apply cross_sum L R ld
    intro U hu W hw
    rw [split U W hu hw a M,card_union_of_disjoint (ld.mono (mem_subs.mp hu).2 (mem_subs.mp hw).2),term_add]
  constructor
  · apply post_extend L R ld lu
    intro W hw
    simpa only [eL,charge,lengthOf,obs,O] using split L W (mem_subs.mpr ⟨ln,Subset.rfl⟩) hw a M
  · apply post_extend R L ld.symm (by rw [union_comm,lu])
    intro W hw
    rw [union_comm R W,add_comm (lengthOf ..)]
    simpa only [eR,charge,lengthOf,obs,O] using split W R hw (mem_subs.mpr ⟨rn,Subset.rfl⟩) a M

private theorem unordered_of_sum_products {R : Type*} [CommRing R] [IsDomain R] (a b x y : R)
    (hs : a+b=x+y) (hp : a*b=x*y) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have zero_ : (a-x)*(a-y)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp zero_ with h|h
  · have ex := sub_eq_zero.mp h
    rw [ex] at hs
    exact Or.inl ⟨ex,add_left_cancel hs⟩
  · have ey := sub_eq_zero.mp h
    rw [ey,add_comm x y] at hs
    exact Or.inr ⟨ey,add_left_cancel hs⟩

end RecoverableCut

open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut in
theorem fixed_core_recognizable_cut_rooted_polynomial_pair {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    (p h : Fin v) (edge : G.Adj p h) (L R : Finset (Fin q))
    (ln : L.Nonempty) (rn : R.Nonempty) (ld : Disjoint L R) (lu : L∪R=univ)
    (hp : p∈tree_metric_hull G (L.image t)) (hh : h∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist h (t j))
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (recog : ∀ S : Finset (Fin q),S.Nonempty →
      (P S.card (tree_metric_hull G (S.image t)).card ↔ S=L ∨ S=R)) (M : ℕ) :
    (poly G t a M p L=poly G t b M p L ∧ poly G t a M h R=poly G t b M h R) ∨
    (poly G t a M p L=poly G t b M h R ∧ poly G t a M h R=poly G t b M p L) := by
  classical
  have laws := saturated_side_polynomial_observations hv G ht t henum a b ha hb hlaw M
  have recognize (c : Fin m → Fin v) : families (obs G t c) P={L,R} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · exact fun hh => (recog S hh.1).mp hh.2
    · intro hh
      have hN : S.Nonempty := hh.elim (fun e => e ▸ ln) (fun e => e ▸ rn)
      exact ⟨hN,(recog S hN).mpr hh⟩
  have eq := laws P
  have ne : L≠R := fun e => (Finset.disjoint_left.mp ld ln.choose_spec (e ▸ ln.choose_spec)).elim
  simp only [recognize,sum_insert (by simpa using ne : L ∉ ({R} : Finset _)),sum_singleton] at eq
  have un (c : Fin m → Fin v) : families (obs G t c) (fun k _ => k=q)={univ} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hh; apply eq_univ_of_card; simpa using hh.2
    · rintro rfl
      exact ⟨ln.mono (subset_univ _),by simp⟩
  have total := (laws (fun k _ => k=q)).1
  rw [un,un,sum_singleton,sum_singleton] at total
  have ea := edge_products G ht t p h edge L R ln rn ld lu hp hh hd sep a M
  have eb := edge_products G ht t p h edge L R ln rn ld lu hp hh hd sep b M
  have sum_ := eq.2
  rw [ea.2.1,ea.2.2,eb.2.1,eb.2.2,add_comm (poly G t a M h R),add_comm (poly G t b M h R)] at sum_
  rw [ea.1,eb.1,eq.1] at total
  have prod_ := add_left_cancel total
  exact unordered_of_sum_products _ _ _ _ sum_ prod_
