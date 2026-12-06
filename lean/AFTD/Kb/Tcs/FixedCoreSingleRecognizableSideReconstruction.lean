import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# fixed_core_single_recognizable_side_reconstruction

Topic: graphs   Node: f1151b804f19

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On a known core with no degree-two vertices, it suffices for just one oriented edge side to be uniquely recognizable from its number of terminals and the size of their unweighted hull. Then the original leaf law recovers arbitrary attachment counts up to automorphism.
-/

open Finset SimpleGraph Polynomial RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut
  OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint
namespace IdentifiableBranch

private theorem image_iff {I J} [DecidableEq J] (f : I → J) (hf : Function.Injective f)
    (x : I) (S : Finset I) : f x∈S.image f ↔ x∈S := by
  simpa [mem_image_of_mem] using (show f x∈S.image f ↔ x∈S from
    ⟨fun h => by rcases mem_image.mp h with ⟨y,hy,eq⟩; exact hf eq ▸ hy,mem_image_of_mem f⟩)


private theorem iso_hull {v} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (e : G ≃g G) (S : Finset (Fin v)) :
    tree_metric_hull G (S.image e)=(tree_metric_hull G S).image e := by
  classical
  have dist (x y : Fin v) : G.dist (e x) (e y)=G.dist x y := by
    obtain ⟨w,hw⟩ := (ht.connected x y).exists_walk_length_eq_dist
    obtain ⟨z,hz⟩ := (ht.connected (e x) (e y)).exists_walk_length_eq_dist
    exact le_antisymm (by simpa [hw] using SimpleGraph.dist_le (w.map e.toHom))
      (by simpa [hz] using SimpleGraph.dist_le (z.map e.symm.toHom))
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [image_iff _ e.injective _ _,tree_metric_hull_mem,tree_metric_hull_mem]
  constructor
  · rintro ⟨u,hu,w,hw,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact ⟨i,hi,j,hj,by simpa only [dist] using h⟩
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨e i,mem_image_of_mem _ hi,e j,mem_image_of_mem _ hj,by simpa only [dist] using h⟩

private theorem charge_sum {v m} (a : Fin m → Fin v) (H : Finset (Fin v)) :
    charge a 1 H=∑ x∈H,paint a x := by
  classical
  simp [charge,paint,sum_add_distrib,sum_card_fiberwise_eq_card_filter]

private theorem geom_pre {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (U : Finset (Fin q)) : pre 1 (obs G t a) U =
    ∑ S ∈ subs (U.image t),term S.card (charge a 1 (tree_metric_hull G S)) := by
  classical
  unfold pre
  apply sum_bij (fun S _ => S.image t)
  · intro S h
    exact mem_subs.mpr ⟨(mem_subs.mp h).1.image _,image_subset_image (mem_subs.mp h).2⟩
  · intro S _ T _ h
    simpa only [←map_eq_image,Finset.map_inj] using h
  · intro S h
    have hs := mem_powerset.mpr (mem_subs.mp h).2
    rw [powerset_image,mem_image] at hs
    obtain ⟨U,hu,rfl⟩ := hs
    exact ⟨U,mem_subs.mpr ⟨by simpa using (mem_subs.mp h).1,mem_powerset.mp hu⟩,rfl⟩
  · intro S _
    rw [card_image_of_injective _ t.injective]
    rfl

private theorem preserved {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → Fin v)
    {p c : Fin v} (edge : G.Adj p c)
    (M : Match G (paint a) (paint b) (side G p c) (side G p c) c c) :
    pre 1 (obs G t a) (labels t (side G p c))=pre 1 (obs G t b) (labels t (side G p c)) := by
  classical
  let R := side G p c
  let L := side G c p
  let tag (u : Fin m → Fin v) (x : Fin v) := if x∈R then paint u x+1 else 0
  have noR (x) (hx : x∈L) : x∉R := by
    change x∈side G c p at hx
    rwa [←side_compl G ht edge,mem_compl] at hx
  let I : Match G (tag a) (tag b) L L p p :=
    ⟨id,rfl,by simp,fun x hx => by simp [tag,noR x hx],fun _ _ _ _ h => h⟩
  have mw (x) (hx : x∈R) : tag a x=tag b (M.run x) := by
    have mem : M.run x∈R := by
      rw [← (show R.image M.run=R from M.image)]
      exact mem_image_of_mem M.run hx
    simp [tag,hx,mem,M.weights x hx]
  let J : Match G (tag a) (tag b) R R c c := { M with weights := mw }
  obtain ⟨K⟩ := join_edge G ht (tag a) (tag b) edge.symm edge.symm I J
  obtain ⟨e,he⟩ := global G _ _ K
  have iffR (x) : e x∈R ↔ x∈R := by
    have w := he x
    by_cases hx : x∈R <;> by_cases hy : e x∈R <;> simp [hx,hy] <;> simp [tag,hx,hy] at w
  have wt (x) (hx : x∈R) : paint a x=paint b (e x) := by
    simpa [tag,hx,(iffR x).mpr hx] using he x
  let T := (labels t R).image t
  have im : T.image e=T := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [image_iff _ e.injective _ _]
    simp only [T,image_labels G t henum,mem_filter,iffR,e.degree_eq]
  have span (S : Finset (Fin v)) (hs : S⊆T) : tree_metric_hull G S⊆R := by
    have hi := tree_metric_hull_mono G hs
    simpa only [T,R,hull_side G ht reg t henum edge] using hi
  rw [geom_pre,geom_pre]
  change (∑ S ∈ subs T,_) = ∑ S ∈ subs T,_
  apply sum_bij (fun S _ => S.image e)
  · intro S h
    exact mem_subs.mpr ⟨(mem_subs.mp h).1.image _,im ▸ image_subset_image (mem_subs.mp h).2⟩
  · intro S _ U _ eq
    have h : S.map e.toEquiv.toEmbedding=U.map e.toEquiv.toEmbedding := by simpa [map_eq_image] using eq
    exact Finset.map_inj.mp h
  · intro S h
    have hs := mem_powerset.mpr (mem_subs.mp h).2
    rw [←im,powerset_image,mem_image] at hs
    obtain ⟨U,hu,rfl⟩ := hs
    exact ⟨U,mem_subs.mpr ⟨by simpa using (mem_subs.mp h).1,mem_powerset.mp hu⟩,rfl⟩
  · intro S h
    rw [card_image_of_injective _ e.injective,iso_hull G ht e,charge_sum,charge_sum,
      sum_image (fun _ _ _ _ h => e.injective h)]
    exact congrArg (term S.card) (sum_congr rfl (fun x hx => wt x (span S (mem_subs.mp h).2 hx)))

end IdentifiableBranch

open Finset SimpleGraph Polynomial RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint IdentifiableBranch in
theorem fixed_core_single_recognizable_side_reconstruction {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (c p : Fin v) (edge : G.Adj c p) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (recog : ∀ S : Finset (Fin q),S.Nonempty → (P S.card (tree_metric_hull G (S.image t)).card ↔
      S=labels t (side G c p))) :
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
    rw [hL,hR,←side_compl G ht edge]
    exact disjoint_compl_right
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht edge (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have laws := saturated_side_polynomial_observations hv G ht t henum a b ha hb hlaw 1
  have tag (u : Fin m → Fin v) : families (obs G t u) P={L} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => (recog S h.1).mp h.2,fun eq => ⟨eq ▸ ln,(recog S (eq ▸ ln)).mpr eq⟩⟩
  have eq := laws P
  simp only [tag,sum_singleton] at eq
  have un (u : Fin m → Fin v) : families (obs G t u) (fun k _ => k=q)={univ} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hh; apply eq_univ_of_card; simpa using hh.2
    · rintro rfl; exact ⟨ln.mono (subset_univ _),by simp⟩
  have total := (laws (fun k _ => k=q)).1
  rw [un,un,sum_singleton,sum_singleton] at total
  have ea := edge_products G ht t p c edge.symm L R ln rn ld lu h1 h2 hd sep a 1
  have eb := edge_products G ht t p c edge.symm L R ln rn ld lu h1 h2 hd sep b 1
  have right_ := ea.2.1.symm.trans (eq.2.trans eb.2.1)
  obtain ⟨M⟩ := side_match G ht t henum reg a b p c p c edge.symm edge.symm (congrArg (fun Z : Code => 1+Z) right_)
  have preR := IdentifiableBranch.preserved G ht t henum reg a b edge.symm M
  change pre 1 (obs G t a) R=pre 1 (obs G t b) R at preR
  rw [ea.1,eb.1,eq.1,preR,right_] at total
  have nz : poly G t b 1 c R≠0 := by
    intro z
    have deg := PlantedSpan.degree G t b 1 c R
    simp only [PlantedSpan.code,z,add_zero,natDegree_one] at deg
    exact (card_pos.mpr rn).ne' deg.symm
  exact matched_edge G ht t henum reg a b p c p c edge edge (mul_right_cancel₀ nz (add_left_cancel total)) right_
