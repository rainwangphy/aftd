import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedCoreRootedSubtreeMassIncidenceRank
import AFTD.Kb.Tcs.FixedCoreExceptionalFlatStepMassIncidence
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FixedCorePinnedInteriorSiteRank
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Code

/-!
# fixed_core_single_cherry_orbit_flat_step_rank

Topic: graphs   Node: c3e9d8c4dfb0

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On any reduced fixed core whose unordered pairs of terminals at distance two form one automorphism orbit, the original flat two-time rows with initial hull size three determine every invariant rational site weight vanishing within one edge of a terminal. This controls every farther-site contribution to the distance-two exceptional layer.
-/

open Finset SimpleGraph MandatoryPlateau PlateauCounts
namespace PlateauFiber
variable {q : ℕ}
private def part {q : ℕ} (S T : Finset (Fin q)) (x : Fin q) : ℕ :=
    if x ∈ S then 0 else if x ∈ T then 1 else 2

private theorem part_counts {q : ℕ} (S T : Finset (Fin q)) (hST : S⊆T) (n : ℕ) :
    (univ.filter fun x => part S T x=n).card =
      if n=0 then S.card else if n=1 then T.card-S.card else if n=2 then q-T.card else 0 := by
  classical
  have h0 : univ.filter (fun x => part S T x=0) = S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h1 : univ.filter (fun x => part S T x=1) = T \ S := by ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S <;> by_cases b:x∈T <;> simp [part,a,b]
  have h2 : univ.filter (fun x => part S T x=2) = univ \ T := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff]; by_cases a:x∈S
    · simp [part,a,hST a]
    · by_cases b:x∈T <;> simp [part,a,b]
  rcases n with _|n
  · simp [h0]
  rcases n with _|n
  · simp [h1,card_sdiff_of_subset hST]
  rcases n with _|n
  · simp [h2,card_sdiff_of_subset (subset_univ T)]
  · have hn : univ.filter (fun x => part S T x=n+3) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x _
      unfold part
      split <;> (try split) <;> omega
    simp [hn]

private theorem match_sets {q : ℕ} {A B C D : Finset (Fin q)} (ha : A⊆C) (hb : B⊆D)
    (hs : A.card=B.card) (ht : C.card=D.card) :
    ∃ e : Equiv.Perm (Fin q), A.map e.toEmbedding=B ∧ C.map e.toEmbedding=D := by
  classical
  obtain ⟨e,he⟩ := terminal_flag_histogram_relabel (part A C) (part B D) (fun n => by
    rw [part_counts A C ha,part_counts B D hb,hs,ht])
  have hfirst (x) : e x ∈ B ↔ x ∈ A := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x ∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part]
  have hsecond (x) : e x ∈ D ↔ x ∈ C := by
    have h := he x
    by_cases h1 : x∈A <;> by_cases h2 : e x∈B <;> by_cases h3 : x∈C <;>
      by_cases h4 : e x∈D <;> simp_all [part,Finset.subset_iff]
  refine ⟨e,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hfirst x).symm
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (hsecond x).symm


private def liftPerm (e : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q+1)) where
  toFun := Fin.lastCases (Fin.last q) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last q) (fun i => (e.symm i).castSucc)
  left_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private def post (e : Equiv.Perm (Fin q)) : Equiv.Perm (Equiv.Perm (Fin (q+1))) where
  toFun p:=p.trans (liftPerm e)
  invFun p:=p.trans (liftPerm e).symm
  left_inv := by intro p; ext i; simp
  right_inv := by intro p; ext i; simp

noncomputable def labels (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) : Finset (Fin q) :=
  univ.filter (fun i => p.symm i.castSucc≤j)

theorem labels_post (p : Equiv.Perm (Fin (q+1))) (e : Equiv.Perm (Fin q)) (j : Fin (q+1)) :
    labels (post e p) j=(labels p j).map e.toEmbedding := by
  ext i; obtain ⟨i,rfl⟩:=e.surjective i
  simp [post,liftPerm,labels]

private theorem post_last (p : Equiv.Perm (Fin (q+1))) (e : Equiv.Perm (Fin q)) (k : Fin (q+1)) :
    post e p k=Fin.last q ↔ p k=Fin.last q := by
  change liftPerm e (p k)=_ ↔ _
  rw [←Equiv.eq_symm_apply]; simp [liftPerm]

noncomputable def fiber (f j k : Fin (q+1)) (A T : Finset (Fin q)) :=
  (univ.filter (fun p : Equiv.Perm (Fin (q+1)) => p k=Fin.last q ∧ labels p f=A ∧ labels p j=T)).card

theorem uniform (f j k : Fin (q+1)) {A B C D : Finset (Fin q)} (ha : A⊆C) (hb : B⊆D)
    (hs : A.card=B.card) (ht : C.card=D.card) : fiber f j k A C=fiber f j k B D := by
  classical
  obtain ⟨e,ea,ec⟩:=match_sets ha hb hs ht
  apply terminal_filter_card_relabel _ _ _ _ (post e)
  intro p; rw [post_last,labels_post,labels_post,←ea,←ec]; simp

theorem labels_card (p : Equiv.Perm (Fin (q+1))) (j k : Fin (q+1)) (pk : p k=Fin.last q) (hj : j<k) :
    (labels p j).card=j.val+1 := by
  classical
  have maps : (labels p j).map Fin.castSuccEmb=(Iic j).map p.toEmbedding := by
    ext y
    refine Fin.lastCases ?_ (fun i => ?_) y
    · simp only [Finset.mem_map,Fin.castSuccEmb_apply,Fin.castSucc_ne_last, false_and, and_false, exists_false, mem_Iic, Equiv.coe_toEmbedding]
      constructor
      · exact False.elim
      · rintro ⟨b,bb,eb⟩
        exact (not_le_of_gt hj) (p.injective (eb.trans pk.symm) ▸ bb)
    · simp only [Finset.mem_map,Fin.castSuccEmb_apply,Fin.castSucc_inj,exists_eq_right,labels,mem_filter,mem_univ,true_and,mem_Iic,Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_,h,p.apply_symm_apply _⟩,fun ⟨b,h,eb⟩ => by simpa [←eb] using h⟩
  simpa using congrArg card maps

theorem subset (p : Equiv.Perm (Fin (q+1))) {f j : Fin (q+1)} (h : f≤j) : labels p f⊆labels p j :=
  fun _ m => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp m).2 h⟩

theorem positive (f j k : Fin (q+1)) (fj : f≤j) (jk : j<k) {A T : Finset (Fin q)}
    (sub : A⊆T) (cs : A.card=f.val+1) (ct : T.card=j.val+1) : 0<fiber f j k A T := by
  classical
  let p:=Equiv.swap k (Fin.last q)
  have pk:p k=Fin.last q:=Equiv.swap_apply_left ..
  rw [←uniform f j k (subset p fj) sub ((labels_card p f k pk (fj.trans_lt jk)).trans cs.symm)
    ((labels_card p j k pk jk).trans ct.symm)]
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,pk,rfl,rfl⟩⟩

end PlateauFiber

open Finset SimpleGraph PlateauCounts MandatoryPlateau PlateauFiber
namespace PlateauProjection
variable {q : ℕ}
noncomputable def pairs (h : Finset (Fin q) → ℕ) (u : ℕ) :=
  univ.filter (fun A : Finset (Fin q) => A.card=2 ∧ h A=u)
noncomputable def extensions (h : Finset (Fin q) → ℕ) (A : Finset (Fin q)) (n w : ℕ) :=
  univ.filter (fun T : Finset (Fin q) => A⊆T ∧ T.card=n ∧ h T=w)

theorem project (hq : 2≤q) (j k : Fin (q+1)) (fj : 1≤j.val) (jk : j<k)
    (h : Finset (Fin q) → ℕ) (B : Finset (Fin q) → ℚ) (u w : ℕ)
    (zero : (∑ p∈univ.filter (fun p : Equiv.Perm (Fin (q+1)) => p k=Fin.last q ∧
      h (labels p ⟨1,by omega⟩)=u ∧ h (labels p j)=w),B (labels p j))=0) :
    ∑ A∈pairs h u,∑ T∈extensions h A (j.val+1) w,B T=0 := by
  classical
  let f : Fin (q+1):=⟨1,by omega⟩
  have le_:f≤j:=fj
  let key (p : Equiv.Perm (Fin (q+1))):=(labels p f,labels p j)
  let Q:=univ.filter (fun p : Equiv.Perm (Fin (q+1)) => p k=Fin.last q ∧ h (labels p f)=u ∧ h (labels p j)=w)
  let F:= (pairs h u).biUnion (fun A => (extensions h A (j.val+1) w).image (fun T => (A,T)))
  have memF (A T : Finset (Fin q)) : (A,T)∈F ↔ A∈pairs h u ∧ T∈extensions h A (j.val+1) w := by simp [F]
  have maps (p) (hp:p∈Q) : key p∈F := by
    obtain ⟨pk,hh,tt⟩:=(mem_filter.mp hp).2
    exact (memF ..).mpr ⟨mem_filter.mpr ⟨mem_univ _,PlateauFiber.labels_card p f k pk (le_.trans_lt jk),hh⟩,
      mem_filter.mpr ⟨mem_univ _,PlateauFiber.subset p le_,PlateauFiber.labels_card p j k pk jk,tt⟩⟩
  let s:=Equiv.swap k (Fin.last q)
  have sk:s k=Fin.last q:=Equiv.swap_apply_left ..
  let C:=fiber f j k (labels s f) (labels s j)
  have positive : 0<C:=PlateauFiber.positive f j k le_ jk (PlateauFiber.subset s le_)
    (PlateauFiber.labels_card s f k sk (le_.trans_lt jk)) (PlateauFiber.labels_card s j k sk jk)
  have cell (A T : Finset (Fin q)) (hF:(A,T)∈F) : (∑ p∈Q.filter (fun p => key p=(A,T)),B (labels p j))=(C:ℚ)*B T := by
    obtain ⟨ha,ht⟩:=(memF ..).mp hF
    obtain ⟨ca,aa⟩:=(mem_filter.mp ha).2
    obtain ⟨at_,ct,tt⟩:=(mem_filter.mp ht).2
    let cell_:=Q.filter (fun p => key p=(A,T))
    have eq : cell_=univ.filter (fun p : Equiv.Perm (Fin (q+1)) => p k=Fin.last q ∧ labels p f=A ∧ labels p j=T) := by
      ext p; simp only [cell_,Q,mem_filter,mem_univ,true_and,key,Prod.mk.injEq]; constructor
      · tauto
      · rintro ⟨pk,pa,pt⟩; exact ⟨⟨pk,pa ▸ aa,pt ▸ tt⟩,pa,pt⟩
    have sz : cell_.card=C:=by
      rw [eq]; exact uniform f j k at_ (PlateauFiber.subset s le_)
        (ca.trans (PlateauFiber.labels_card s f k sk (le_.trans_lt jk)).symm) (ct.trans (PlateauFiber.labels_card s j k sk jk).symm)
    change (∑ p∈cell_,_)=_
    rw [sum_congr rfl (fun p hp => congrArg B (congrArg Prod.snd (mem_filter.mp hp).2)),sum_const,sz,nsmul_eq_mul]
  have prod_sum : (∑ z∈F,B z.2)=∑ A∈pairs h u,∑ T∈extensions h A (j.val+1) w,B T := by
    unfold F; rw [sum_biUnion]
    · apply sum_congr rfl; intro A _
      rw [sum_image]; intro x _ y _; exact fun h => congrArg Prod.snd h
    · intro A _ D _ ne; apply Finset.disjoint_left.mpr
      rintro _ hx hy; obtain ⟨_,_,rfl⟩:=mem_image.mp hx; obtain ⟨_,_,ex⟩:=mem_image.mp hy
      exact ne (congrArg Prod.fst ex).symm
  apply mul_left_cancel₀ (show (C:ℚ)≠0 by exact_mod_cast positive.ne')
  rw [mul_zero]
  rw [←prod_sum,mul_sum,←zero,←sum_fiberwise_of_maps_to maps (fun p => B (labels p j))]
  apply sum_congr rfl; rintro ⟨A,T⟩ hx; exact (cell A T hx).symm
end PlateauProjection

open Finset SimpleGraph SaturatedCutMetric MandatoryPlateau PlateauCounts PlateauProjection PlateauFiber
namespace CherryRows
variable {v q : ℕ}

noncomputable def H (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (S : Finset (Fin q)) := tree_metric_hull G (S.image t)
noncomputable def B (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (S : Finset (Fin q)) := ∑ x∈H G t S,a x

theorem relabel (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (e : G ≃g G) (p : Equiv.Perm (Fin q)) (lab : ∀ i,e (t i)=t (p i)) (S : Finset (Fin q)) :
    H G t (S.map p.toEmbedding)=(H G t S).image e := by
  classical
  have ids : ((S.map p.toEmbedding).image t)=(S.image t).image e:=by
    ext y; simp only [mem_image,mem_map,Equiv.coe_toEmbedding,←lab]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩; exact ⟨_,⟨_,hi,rfl⟩,lab i⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩; exact ⟨_,⟨_,hi,rfl⟩,(lab i).symm⟩
  unfold H; rw [ids]; ext x; obtain ⟨y,rfl⟩:=e.surjective x
  rw [e.injective.mem_finset_image,tree_metric_hull_mem,tree_metric_hull_mem]
  constructor
  · rintro ⟨u,hu,w,hw,h⟩
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu; obtain ⟨j,hj,rfl⟩:=mem_image.mp hw
    exact ⟨i,hi,j,hj,by simpa only [AnchorOrbit.iso_dist G ht e] using h⟩
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨e i,mem_image_of_mem _ hi,e j,mem_image_of_mem _ hj,by simpa only [AnchorOrbit.iso_dist G ht e] using h⟩

theorem one_seed (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ i,G.degree (t i)=1) (hq : 3≤q) (a : Fin v → ℚ) (zeroT : ∀ i,a (t i)=0)
    (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (u : ℕ) (A : Finset (Fin q))
    (memA : A∈pairs (fun T => (H G t T).card) u)
    (orbit : ∀ C∈pairs (fun T => (H G t T).card) u,∃ (e : G ≃g G) (p : Equiv.Perm (Fin q)),
      (∀ i,e (t i)=t (p i)) ∧ A.map p.toEmbedding=C)
    (hw : ∀ (j k : Fin (q+1)), 2≤j.val → 2≤k.val → ∀ w : ℕ,
      ∑ x,a x*(MandatoryPlateau.count G t (by omega) x j k u w w : ℚ)=0)
    (n w : ℕ) (enough : 3≤n) (upto : n≤q) :
    ∑ T∈extensions (fun T => (H G t T).card) A n w,B G t a T=0 := by
  classical
  let j:Fin (q+1):=⟨n-1,by omega⟩
  let k:Fin (q+1):=⟨n,by omega⟩
  have jk:k.val=j.val+1:=by dsimp [k,j]; omega
  let h:Finset (Fin q) → ℕ:=fun T => (H G t T).card
  let b:=B G t a
  have flat:=fixed_core_exceptional_flat_step_mass_incidence G ht t hd (by omega) j k (by dsimp [j];omega) jk a zeroT u w
  rw [hw j k (by dsimp [j];omega) (by dsimp [k];omega) w] at flat
  have ab:=project (by omega : 2≤q) j k (by dsimp [j];omega) (by show j.val<k.val;omega) h b u w flat.symm
  change (∑ C∈pairs h u,∑ T∈extensions h C (j.val+1) w,b T)=0 at ab
  have nval:j.val+1=n:=jk.symm
  rw [nval] at ab
  have each (C) (hc:C∈pairs h u) :
      (∑ T∈extensions h C n w,b T)=∑ T∈extensions h A n w,b T := by
    obtain ⟨e,p,hh,ac⟩:=orbit C hc
    have size (T : Finset (Fin q)) : h (T.map p.toEmbedding)=h T:=by
      dsimp only [h]; rw [relabel G ht t e p hh,card_image_of_injective _ e.injective]
    have same (T) : b (T.map p.toEmbedding)=b T:=by
      dsimp only [b,B]; rw [relabel G ht t e p hh,sum_image (fun _ _ _ _ eq => e.injective eq)]
      exact sum_congr rfl (fun x _ => inv e x)
    symm
    apply sum_bij (fun T _ => T.map p.toEmbedding)
    · intro T hT; obtain ⟨sub,nn,ww⟩:=(mem_filter.mp hT).2
      exact mem_filter.mpr ⟨mem_univ _,ac ▸ map_subset_map.mpr sub,(card_map _).trans nn,(size T).trans ww⟩
    · intro T _ U _ eq; exact map_injective _ eq
    · intro T hT
      let U:=T.map p.symm.toEmbedding
      have ut:U.map p.toEmbedding=T:=by ext i; simp [U]
      refine ⟨U,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,ut⟩
      · apply (map_subset_map (f:=p.toEmbedding)).mp; rw [ac,ut]; exact (mem_filter.mp hT).2.1
      · rw [←card_map p.toEmbedding,ut]; exact (mem_filter.mp hT).2.2.1
      · rw [←size U,ut]; exact (mem_filter.mp hT).2.2.2
    · intro T _; exact (same T).symm
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at ab
  exact (mul_eq_zero.mp ab).resolve_left (by exact_mod_cast (card_pos.mpr ⟨A,memA⟩).ne')
end CherryRows

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric
namespace CherryExterior
variable {v q : ℕ}
private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩

private theorem adj_segment {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) {p v : V} (h : G.Adj p v) : coreMetricInterval G p v={p,v} := by
  ext z
  rw [core_interval_mem,dist_eq_one_iff_adj.mpr h]
  constructor
  · intro hz
    have hh : G.dist p z=0 ∨ G.dist z v=0 := by omega
    rcases hh with hh|hh
    · simpa [(ht.connected.dist_eq_zero_iff.mp hh).symm]
    · simp [ht.connected.dist_eq_zero_iff.mp hh]
  · intro hz
    rcases mem_insert.mp hz with rfl|hz
    · simpa using dist_eq_one_iff_adj.mpr h
    · rw [mem_singleton.mp hz]; simpa using dist_eq_one_iff_adj.mpr h

private theorem hull_leaf_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (u v p : V) (hu : G.degree u=1)
    (up : G.Adj u p) (vp : G.Adj v p) (hne : u≠v) (R : Finset V) :
    tree_metric_hull G (insert u (insert v R)) = insert u (insert v (tree_metric_hull G (insert p R))) := by
  classical
  have huv := leaf_first_step_distance G ht.connected u p v hu up hne
  have hp : p ∈ tree_metric_hull G (insert u (insert v R)) := by
    apply tree_metric_hull_mem.mpr
    exact ⟨u,mem_insert_self ..,v,mem_insert_of_mem (mem_insert_self ..),by rw [dist_eq_one_iff_adj.mpr up,huv]⟩
  rw [← (tree_metric_hull_insert_iff ht).mpr hp,rooted_hull G ht _ p (mem_insert_self ..),
    rooted_hull G ht (insert p R) p (mem_insert_self ..)]
  simp only [biUnion_insert,adj_segment ht up.symm,adj_segment ht vp.symm]
  ext z
  simp only [mem_insert,mem_singleton,mem_union]
  have hp0 : p ∈ coreMetricInterval G p p := (core_interval_mem ..).mpr (by simp)
  by_cases hz : z=p
  · simp [hz,hp0]
  · tauto


noncomputable def signal (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (c : Fin v) (S : Finset (Fin q)) : Code :=
  StoppedDescent.constQ (∑ x∈rootHull G c (S.image t),a x)*term S.card (rootHull G c (S.image t)).card

noncomputable def score (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (S : Finset (Fin q)) : Code :=
  StoppedDescent.constQ (∑ x∈tree_metric_hull G (S.image t),a x)*term S.card (tree_metric_hull G (S.image t)).card

private theorem attach (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (c : Fin v) (i : Fin q) (hi : G.degree (t i)=1) (ci : G.Adj c (t i))
    (T : Finset (Fin q)) (out : i∉T) :
    rootHull G c ((insert i T).image t)=insert (t i) (rootHull G c (T.image t)) ∧ t i∉rootHull G c (T.image t) := by
  classical
  have ext_ : c∈rootHull G c (T.image t):=tree_metric_hull_extensive G _ (mem_insert_self ..)
  constructor
  · unfold rootHull at *
    rw [rooted_hull G ht _ c (mem_insert_self ..)] at ext_
    rw [image_insert,insert_comm c,rooted_hull G ht _ c (mem_insert_of_mem (mem_insert_self ..)),biUnion_insert,
      adj_segment ht ci,rooted_hull G ht _ c (mem_insert_self ..)]
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ((rfl|rfl)|hx)
      · exact Or.inr ext_
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl|hx)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hx
  · intro hx
    rcases mem_insert.mp ((tree_metric_hull_terminal_iff ht _ hi).mp hx) with e|m
    · exact ci.ne e.symm
    · obtain ⟨j,hj,e⟩:=mem_image.mp m; exact out (t.injective e ▸ hj)

theorem add_one (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin v → ℚ)
    (c : Fin v) (i : Fin q) (hi : G.degree (t i)=1) (ci : G.Adj c (t i)) (van : a (t i)=0)
    (T : Finset (Fin q)) (out : i∉T) :
    signal G t a c (insert i T)=signal G t a c T*term 1 1 := by
  classical
  obtain ⟨eq,no⟩:=attach G ht t c i hi ci T out
  simp only [signal,eq,sum_insert no,van,zero_add,card_insert_of_notMem out,card_insert_of_notMem no,term_add,mul_assoc]

theorem restore (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin v → ℚ)
    (c : Fin v) (i : Fin q) (hi : G.degree (t i)=1) (ci : G.Adj c (t i)) (van : a (t i)=0)
    (S : Finset (Fin q)) (out : i∉S) :
    (∑ T∈(insert i S).powerset,signal G t a c T)=(∑ T∈S.powerset,signal G t a c T)*(1+term 1 1) := by
  classical
  rw [sum_powerset_insert out,mul_add,mul_one,sum_mul]
  apply congrArg (fun x : Code => _+x)
  apply sum_congr rfl; intro T h; exact add_one G ht t a c i hi ci van T (fun mem => out (mem_powerset.mp h mem))

theorem fix_pair (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin v → ℚ)
    (c : Fin v) (i j : Fin q) (ne : i≠j) (hi : G.degree (t i)=1)
    (ci : G.Adj c (t i)) (cj : G.Adj c (t j)) (T : Finset (Fin q)) :
    score G t a (insert i (insert j T))=signal G t a c (insert i (insert j T)) := by
  classical
  let S:=(insert i (insert j T)).image t
  have cm : c∈tree_metric_hull G S:=by
    apply tree_metric_hull_mem.mpr
    refine ⟨_,mem_image_of_mem _ (mem_insert_self ..),_,mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self ..)),?_⟩
    rw [dist_eq_one_iff_adj.mpr ci.symm,dist_eq_one_iff_adj.mpr cj,
      leaf_first_step_distance G ht.connected (t i) c (t j) hi ci.symm (t.injective.ne ne),dist_eq_one_iff_adj.mpr cj]
  have h:rootHull G c S=tree_metric_hull G S:=(tree_metric_hull_insert_iff ht).mpr cm
  change StoppedDescent.constQ (∑ x∈tree_metric_hull G S,a x)*term _ (tree_metric_hull G S).card=StoppedDescent.constQ (∑ x∈rootHull G c S,a x)*term _ (rootHull G c S).card
  simp only [h]

theorem restore_pair (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin v → ℚ)
    (c : Fin v) (i j : Fin q) (ne : i≠j) (hi : G.degree (t i)=1) (hj : G.degree (t j)=1)
    (ci : G.Adj c (t i)) (cj : G.Adj c (t j)) (zni : a (t i)=0) (znj : a (t j)=0)
    (obs : (∑ T∈((univ.erase i).erase j).powerset,score G t a (insert i (insert j T)))=0) :
    (∑ T : Finset (Fin q),signal G t a c T)=0 := by
  classical
  let E:=(univ.erase i).erase j
  have outI:i∉E:=fun h => notMem_erase i univ (mem_erase.mp h).2
  have outJ:j∉E:=notMem_erase _ _
  have full:insert i (insert j E)=univ:=by
    change insert i (insert j ((univ.erase i).erase j))=univ
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩),insert_erase (mem_univ _)]
  have reduce_ (T) (h:T∈E.powerset) : score G t a (insert i (insert j T))=signal G t a c T*term 1 1*term 1 1 := by
    have it:i∉T:=fun m => outI (mem_powerset.mp h m)
    have jt:j∉T:=fun m => outJ (mem_powerset.mp h m)
    rw [fix_pair G ht t a c i j ne hi ci cj,add_one G ht t a c i hi ci zni _ (by simp [ne,it]),
      add_one G ht t a c j hj cj znj T jt]
  change (∑ T∈E.powerset,_)=0 at obs
  rw [sum_congr rfl reduce_,←sum_mul,←sum_mul] at obs
  have nz:term 1 1≠0:=by
    have nx : (X : Code)≠1:=by simpa only [map_one] using (Polynomial.X_ne_C (1 : ℚ[X]))
    simp [term,sub_ne_zero,nx]
  have e0:= (mul_eq_zero.mp ((mul_eq_zero.mp obs).resolve_right nz)).resolve_right nz
  have r:=restore G ht t a c i hi ci zni (insert j E) (by simp [ne,outI])
  rw [full,powerset_univ,restore G ht t a c j hj cj znj E outJ,e0,zero_mul,zero_mul] at r
  exact r
end CherryExterior

open SimpleGraph Finset SaturatedSide PlateauProjection CherryRows CherryExterior
namespace CherryMeasure
variable {v q : ℕ}
theorem insert_pair_sum (i j : Fin q) (f : Finset (Fin q) → Code) :
    (∑ T∈((univ.erase i).erase j).powerset,f (insert i (insert j T)))=
    ∑ S∈univ.filter (fun S : Finset (Fin q) => ({i,j} : Finset (Fin q))⊆S),f S := by
  classical
  apply sum_bij (fun T _ => insert i (insert j T))
  · intro T _; exact mem_filter.mpr ⟨mem_univ _,by simp⟩
  · intro T ht U hu eq
    have ii (W) (h:W∈((univ.erase i).erase j).powerset) : i∉W ∧ j∉W :=
      ⟨fun m => notMem_erase i univ (mem_erase.mp (mem_powerset.mp h m)).2,
       fun m => notMem_erase j _ (mem_powerset.mp h m)⟩
    ext x
    by_cases xi:x=i
    · simpa [xi,(ii T ht).1,(ii U hu).1]
    by_cases xj:x=j
    · simpa [xj,(ii T ht).2,(ii U hu).2]
    simpa [xi,xj] using (congrArg (fun W : Finset (Fin q) => x∈W) eq).to_iff
  · intro S h; have sub:({i,j} : Finset (Fin q))⊆S:=(mem_filter.mp h).2
    refine ⟨(S.erase i).erase j,mem_powerset.mpr (erase_subset_erase j (erase_subset_erase i (subset_univ _))),?_⟩
    ext x; by_cases xi:x=i
    · simp [xi,sub (mem_insert_self ..)]
    by_cases xj:x=j
    · simp [xj,sub (mem_insert_of_mem (mem_singleton_self _))]
    simp [xi,xj]
  · simp

theorem total (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (A : Finset (Fin q))
    (ca : A.card=2) (base : B G t a A=0)
    (measured : ∀ n w,3≤n → n≤q → ∑ T∈extensions (fun T => (H G t T).card) A n w,B G t a T=0) :
    ∑ S∈univ.filter (fun T : Finset (Fin q) => A⊆T),score G t a S=0 := by
  classical
  let h (T):=(H G t T).card
  let k (T : Finset (Fin q)):=(T.card,h T)
  let U:=univ.filter (fun T : Finset (Fin q) => A⊆T)
  change (∑ S∈U,_)=_
  rw [←sum_fiberwise_of_maps_to (fun S hs => mem_image_of_mem k hs) (score G t a)]
  apply sum_eq_zero; rintro ⟨n,w⟩ hk
  obtain ⟨S,hS,eq⟩:=mem_image.mp hk
  have nu:S.card=n:=congrArg Prod.fst eq
  have low:2≤n:=ca ▸ nu ▸ card_le_card (mem_filter.mp hS).2
  have upper:n≤q:=by simpa [nu] using (card_le_univ S)
  have cell : U.filter (fun S => k S=(n,w))=extensions h A n w:=by
    ext T; simp [extensions,U,k,and_assoc]
  rw [cell]
  by_cases two:n=2
  · apply sum_eq_zero; intro T ht
    have eqA:A=T:=eq_of_subset_of_card_le (mem_filter.mp ht).2.1 (by rw [(mem_filter.mp ht).2.2.1,two,ca])
    subst T
    change StoppedDescent.constQ (B G t a A)*_=0
    simp [base,StoppedDescent.constQ]
  · have z:=measured n w (by omega) upper
    change (∑ T∈extensions h A n w,B G t a T)=0 at z
    have term_ (T) (hT:T∈extensions h A n w) : score G t a T=StoppedDescent.constQ (B G t a T)*term n w:=by
      change StoppedDescent.constQ (B G t a T)*term T.card (h T)=_
      rw [(mem_filter.mp hT).2.2.1,(mem_filter.mp hT).2.2.2]
    rw [sum_congr rfl term_,←sum_mul]
    simp only [StoppedDescent.constQ,←map_sum,z,map_zero,zero_mul]
end CherryMeasure

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric CherryRows PlateauProjection CherryExterior
namespace CherryIncidence
variable {v q : ℕ}
end CherryIncidence

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric CherryRows PlateauProjection CherryExterior CherryIncidence in
theorem fixed_core_single_cherry_orbit_flat_step_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hq : 3≤q) (hd : ∀ x,G.degree x=1 ↔ ∃ l,t l=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (i j : Fin q) (ne : i≠j) (c : Fin v) (ci : G.Adj c (t i)) (cj : G.Adj c (t j))
    (orbit : ∀ C∈PlateauProjection.pairs (fun T => (CherryRows.H G t T).card) 3,∃ (e : G ≃g G) (p : Equiv.Perm (Fin q)),
      (∀ l,e (t l)=t (p l)) ∧ ({i,j} : Finset (Fin q)).map p.toEmbedding=C)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (prior : ∀ x l,G.dist x (t l)<2 → a x=0)
    (hw : ∀ (j k : Fin (q+1)),2≤j.val → 2≤k.val → ∀ w : ℕ,
      ∑ x,a x*(MandatoryPlateau.count G t (by omega) x j k 3 w w : ℚ)=0) :
    ∀ x,a x=0 := by
  classical
  let A:Finset (Fin q):={i,j}
  have ca:A.card=2:=by simp [A,ne]
  have leaf (l):= (hd (t l)).mpr ⟨l,rfl⟩
  have tip0 (l):a (t l)=0:=prior _ l (by simp)
  have c0:a c=0:=prior c i (by rw [dist_eq_one_iff_adj.mpr ci]; decide)
  have ij:t i≠t j:=t.injective.ne ne
  have cd:=leaf_first_step_distance G ht.connected (t i) c (t j) (leaf i) ci.symm ij
  rw [dist_eq_one_iff_adj.mpr cj] at cd
  have hh : (H G t A).card=3:=by simp [H,A,tree_two_point_hull_card G ht,cd]
  have pa:A∈pairs (fun T => (H G t T).card) 3:=mem_filter.mpr ⟨mem_univ _,ca,hh⟩
  have sites : H G t A={t i,t j,c}:=by
    symm; apply eq_of_subset_of_card_le
    · have early:A.image t⊆H G t A:=tree_metric_hull_extensive G _
      apply insert_subset (early (mem_image_of_mem _ (mem_insert_self ..)))
      apply insert_subset (early (mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self _))))
      apply singleton_subset_iff.mpr
      exact tree_metric_hull_mem.mpr ⟨t i,mem_image_of_mem _ (mem_insert_self ..),t j,
        mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self _)),by rw [dist_eq_one_iff_adj.mpr ci.symm,dist_eq_one_iff_adj.mpr cj,cd]⟩
    · simp [hh,ij,ci.symm.ne,cj.symm.ne]
  have base : B G t a A=0:=by simp [B,sites,ij,ci.symm.ne,cj.symm.ne,tip0,c0]
  have sum:=CherryMeasure.total G t a A ca base (fun n w en up => CherryRows.one_seed G ht t leaf hq a tip0 inv 3 A pa orbit hw n w en up)
  have ref:=CherryMeasure.insert_pair_sum i j (score G t a)
  have all_:=CherryExterior.restore_pair G ht t a c i j ne (leaf i) (leaf j) ci cj (tip0 i) (tip0 j) (ref.trans sum)
  have rootc : G.degree c≠1:=by
    intro deg
    exact ij (leaf_first_step_distance_unique_neighbor G _ _ deg ci _ cj).symm
  apply reduced_core_rooted_subtree_mass_incidence_rank G ht t hd reg c rootc a inv c0 tip0
  have singleton : rootHull G c (∅ : Finset (Fin v))={c}:=by
    ext x; simp only [rootHull,insert_empty_eq,tree_metric_hull_mem,mem_singleton,exists_eq_left,SimpleGraph.dist_self]
    constructor
    · intro h; exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist c x=0)).symm
    · rintro rfl; simp
  have empty : signal G t a c ∅=0:=by simp [signal,singleton,c0,StoppedDescent.constQ]
  have re:=sum_erase_add ((univ : Finset (Fin q)).powerset) (signal G t a c) (mem_powerset.mpr (empty_subset _))
  rw [empty,add_zero,powerset_univ] at re
  exact re.trans all_
