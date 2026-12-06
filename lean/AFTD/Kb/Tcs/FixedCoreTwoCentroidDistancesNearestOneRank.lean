import AFTD.Prelude
import AFTD.Kb.Tcs.ArbitraryCoreCenteredTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCentroidDistanceMoment
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_two_centroid_distances_nearest_one_rank

Topic: graphs   Node: c26787bc1d4e

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

The distance-one opening rank holds on any core with a strict terminal centroid whenever early anchored hulls of each common size and terminal count require at most two distinct numbers of additional vertices to reach that centroid. All criteria involve only the known unweighted tree.
-/

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck
namespace MedianCuts
variable {v q : ℕ}

theorem zeroth (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d : ℕ) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(count G t x d k l u w : ℚ)=0) (k u : ℕ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1=0 := by
  classical
  have eq:=((fixed_core_nearest_suffix_cut_kernel G t d a).mp zero_) k u 0 (q-(k+1))
  unfold cutRows at eq
  have cell (z : History v q) (ez : z∈earlyHistories G t d k u) : (freeLabels z).card=q-(k+1) := by
    have sub:=mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ez).2.2).1
    simp only [freeLabels,card_sdiff_of_subset sub.1,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,sub.2]
    omega
  have one (z : History v q) (ez : z∈earlyHistories G t d k u) : (((freeSites G t z).powersetCard 0).filter
      (fun D => (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) D).card=q-(k+1))).card=1 := by
    rw [powersetCard_zero]
    have hit : (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) ∅).card=q-(k+1) := by simp [HullCut.allowed,cell z ez]
    rw [filter_singleton]; simp [hit]
  rw [←eq]
  apply sum_congr rfl; intro z hz; rw [one z hz,Nat.cast_one,mul_one]

theorem two_point {I : Type*} (S : Finset I) (a : I → ℚ) (d : I → ℕ) (m n : ℕ)
    (two : ∀ i∈S,d i=m ∨ d i=n) (total : ∑ i∈S,a i=0) (mom : ∑ i∈S,a i*(d i : ℚ)=0)
    (F : ℕ → ℚ) : ∑ i∈S,a i*F (d i)=0 := by
  classical
  by_cases same:m=n
  · have h (i) (hi : i∈S) : d i=m:=by rcases two i hi with h|h <;> simp_all
    rw [sum_congr rfl (fun i hi => congrArg (fun j => a i*F j) (h i hi)),←sum_mul,total,zero_mul]
  · let g:=(F n-F m)/((n : ℚ)-m)
    let f:=F m-g*m
    have ne : (n : ℚ)-m≠0:=sub_ne_zero.mpr (by exact_mod_cast Ne.symm same)
    have atn : g*((n : ℚ)-m)=F n-F m := div_mul_cancel₀ _ ne
    have affine (i) (hi : i∈S) : a i*F (d i)=f*a i+g*(a i*(d i : ℚ)) := by
      rcases two i hi with h|h <;> rw [h] <;> dsimp only [f]
      · ring
      · linear_combination -(a i)*atn
    rw [sum_congr rfl affine,sum_add_distrib,←mul_sum,←mul_sum,total,mom,mul_zero,mul_zero,add_zero]

theorem rows {v q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (c : Fin v)
    (strict : ∀ p,G.Adj c p → 2*(labels t (side G c p)).card<q) (d : ℕ) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(count G t x d k l u w : ℚ)=0)
    (two : ∀ k u,∃ m n,∀ z∈earlyHistories G t d k u,extension G t c z=m ∨ extension G t c z=n)
    (k u : ℕ) (F : ℕ → ℚ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1*F (u+extension G t c z)=0 := by
  obtain ⟨m,n,h⟩:=two k u
  exact two_point _ _ _ m n h (zeroth G t d a zero_ k u) (fixed_core_nearest_suffix_centroid_distance_moment G ht t c strict d a zero_ k u) (fun e => F (u+e))
end MedianCuts

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SaturatedCutMetric
namespace MedianCells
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

private theorem dist_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.Connected)
    (u x v : V) (hdeg : G.degree u = 1) (hx : G.Adj u x) (huv : u ≠ v) :
    G.dist u v = G.dist x v + 1 := by
  obtain ⟨p, hp, hlen⟩ := (ht u v).exists_path_of_dist
  have hnil : ¬ p.Nil := fun hn => huv (hp.nil_iff_eq.mp hn)
  cases p with
  | nil => exact (hnil Walk.Nil.nil).elim
  | cons hadj p' =>
    obtain ⟨w, -, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have h_eq : _ = x := (hu_uniq _ hadj).trans (hu_uniq x hx).symm
    rcases h_eq
    have hle1 : G.dist x v ≤ p'.length := G.dist_le p'
    have hlen' : (Walk.cons hadj p').length = p'.length + 1 := Walk.length_cons hadj p'
    rw [hlen'] at hlen
    have hle2 : G.dist u v ≤ G.dist u x + G.dist x v := ht.dist_triangle
    have hux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hx
    rw [hux] at hle2
    omega


theorem centered_size {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (i : Fin q) (hl : G.degree (t i)=1) (x c : Fin v) (e : G.Adj (t i) x) (ne : t i≠c) (S : Finset (Fin q)) :
    (hullSet G t x i S).card+MedianCuts.extension G t c ((x,i),S)=(rootHull G c ((insert i S).image t)).card := by
  let H:=hullSet G t x i S
  let P:=pathSet G (t i) c
  have d:=dist_leaf G ht.connected (t i) x c hl e ne
  have adj:=dist_eq_one_iff_adj.mpr e
  have sub : pathSet G (t i) x⊆P := by
    intro y hy; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have h:= (mem_filter.mp hy).2
    have t1:=ht.connected.dist_triangle (u:=y) (v:=x) (w:=c)
    have t2:=ht.connected.dist_triangle (u:=t i) (v:=y) (w:=c)
    omega
  have un : H∪P=rootHull G c ((insert i S).image t) := by
    unfold rootHull
    rw [rooted_hull G ht _ (t i) (mem_insert_of_mem (mem_image_of_mem t (mem_insert_self ..)))]
    have self : coreMetricInterval G (t i) (t i)⊆P := by
      intro y hy
      have h:=(core_interval_mem ..).mp hy
      rw [SimpleGraph.dist_self] at h
      have e:=ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (t i) y=0)
      subst y; simp [P,pathSet]
    ext y
    simp only [H,hullSet,mem_union,P,pathSet,mem_filter,mem_univ,true_and,mem_biUnion,mem_insert,
      mem_image,exists_exists_and_eq_and,core_interval_mem]
    constructor
    · rintro ((first|⟨j,hj,h⟩)|last)
      · exact ⟨c,Or.inl rfl,(mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,first⟩))).2⟩
      · exact ⟨t j,Or.inr ⟨j,Or.inr hj,rfl⟩,h⟩
      · exact ⟨c,Or.inl rfl,last⟩
    · rintro ⟨z,(rfl|⟨j,(rfl|hj),rfl⟩),hz⟩
      · exact Or.inr hz
      · exact Or.inr (mem_filter.mp (self ((core_interval_mem ..).mpr hz))).2
      · exact Or.inl (Or.inr ⟨j,hj,hz⟩)
  change H.card+(P\H).card=_
  rw [←un,←(show H∪(P\H)=H∪P from union_sdiff_self_eq_union),card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h))]
end MedianCells

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SaturatedCutMetric MedianCuts
namespace MedianCells
variable {v q : ℕ}
private theorem insert_sum {K R : Type*} [DecidableEq K] [AddCommMonoid R] (s : Finset K) (i : K)
    (hi : i∈s) (f : Finset K → R) :
    (∑ U∈(s.erase i).powerset,f (insert i U))=∑ T∈s.powerset.filter (fun T => i∈T),f T := by
  classical
  apply sum_bij (fun U _ => insert i U)
  · intro U h
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ((mem_powerset.mp h).trans (erase_subset _ _))),mem_insert_self ..⟩
  · intro U hU W hW eq
    have au : i∉U := fun hu => notMem_erase i s (mem_powerset.mp hU hu)
    have aw : i∉W := fun hw => notMem_erase i s (mem_powerset.mp hW hw)
    simpa [au,aw] using congrArg (fun T : Finset K => T.erase i) eq
  · intro T h
    obtain ⟨sub,mem⟩ := mem_filter.mp h
    exact ⟨T.erase i,mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp sub)),insert_erase mem⟩
  · simp

theorem weighted (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (c : Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (np : G.degree c≠1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (obs : ∀ k u (f : ℕ → ℚ),
      ∑ z∈earlyHistories G t 1 k u,a z.1.1*f (u+extension G t c z)=0)
    (F : ℕ → ℕ → ℚ) :
    ∑ U : Finset (Fin q),(∑ i∈U,a (N i))*F (U.card-1) (rootHull G c (U.image t)).card=0 := by
  classical
  let J:=(univ : Finset (History v q)).filter (fun z => G.dist z.1.1 (t z.1.2)=1 ∧ z.2⊆univ.erase z.1.2)
  let key (z : History v q):=(z.2.card,(hullSet G t z.1.1 z.1.2 z.2).card)
  let W (z : History v q):=a z.1.1*F (key z).1 ((key z).2+extension G t c z)
  have bin (k u : ℕ) : J.filter (fun z => key z=(k,u))=earlyHistories G t 1 k u := by
    ext z; simp only [J,key,earlyHistories,mem_filter,mem_univ,true_and,Prod.mk.injEq,mem_powersetCard]; tauto
  have zero : ∑ z∈J,W z=0 := by
    rw [←sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem key hz) W]
    apply sum_eq_zero; rintro ⟨k,u⟩ _
    change (∑ z∈J.filter (fun z => key z=(k,u)),W z)=0
    rw [←obs k u (F k),←bin]
    apply sum_congr rfl; intro z hz
    simp only [W,(mem_filter.mp hz).2]
  let B (U : Finset (Fin q)):=F (U.card-1) (rootHull G c (U.image t)).card
  have entry (i : Fin q) (S : Finset (Fin q)) (hs : S⊆univ.erase i) :
      W ((N i,i),S)=a (N i)*B (insert i S) := by
    have ni:i∉S:=fun h => notMem_erase i univ (hs h)
    have edge := (dist_eq_one_iff_adj.mp ((hn i (N i)).mpr rfl)).symm
    have ne:t i≠c:=fun eq => np ((hd _).mpr ⟨i,eq⟩)
    simp only [W,key,B,card_insert_of_notMem ni,Nat.add_sub_cancel,centered_size G ht t i ((hd _).mpr ⟨i,rfl⟩) (N i) c edge ne S]
  dsimp only [J] at zero
  rw [sum_filter] at zero
  simp only [Fintype.sum_prod_type] at zero
  rw [sum_comm] at zero
  have onlyN (i : Fin q) : (∑ x : Fin v,∑ S : Finset (Fin q),if G.dist x (t i)=1 ∧ S⊆univ.erase i then W ((x,i),S) else 0)=
      ∑ S∈(univ.erase i).powerset,a (N i)*B (insert i S) := by
    rw [sum_eq_single (N i)]
    · simp only [(hn i _).mpr rfl,true_and,←sum_filter]
      have ff : univ.filter (fun S : Finset (Fin q) => S⊆univ.erase i)=(univ.erase i).powerset := by ext; simp
      rw [ff]; exact sum_congr rfl (fun S hs => entry i S (mem_powerset.mp hs))
    · intro x _ neq; simp [hn,neq]
    · simp
  change (∑ i : Fin q,∑ x : Fin v,∑ S : Finset (Fin q),if G.dist x (t i)=1 ∧ S⊆univ.erase i then W ((x,i),S) else 0)=0 at zero
  have move (i : Fin q) : (∑ S∈(univ.erase i).powerset,a (N i)*B (insert i S))=∑ U : Finset (Fin q),if i∈U then a (N i)*B U else 0 := by
    simpa only [powerset_univ,sum_filter] using insert_sum univ i (mem_univ _) (fun U => a (N i)*B U)
  simp_rw [onlyN,move] at zero
  rw [sum_comm] at zero
  rw [←zero]
  apply sum_congr rfl; intro U _
  change (∑ i∈U,a (N i))*B U=_
  rw [sum_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
end MedianCells

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct TipIncidence
namespace MedianLayer

theorem recovered {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (obs : ∀ k u (f : ℕ → ℚ),∑ z∈TerminalCutDeck.earlyHistories G t 1 k u,a z.1.1*f (u+MedianCuts.extension G t c z)=0) :
    ∀ x,a x=0 := by
  classical
  have hl (i : Fin q) := (hd (t i)).mpr ⟨i,rfl⟩
  choose N hN using fun i => (degree_eq_one_iff_existsUnique_adj.mp (hl i)).exists
  have hn (i : Fin q) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun e => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ e,fun e => e ▸ hN i⟩
  let b:=fun i => a (N i)
  have bi (e : G ≃g G) (i j) (he : e (t i)=t j) : b i=b j := by
    have ha:=e.map_rel_iff.mpr (hN i)
    rw [he] at ha
    exact (inv e (N i)).symm.trans (congrArg a (leaf_first_step_distance_unique_neighbor G _ _ (hl j) (hN j) _ ha))
  let len (U : Finset (Fin q)):=(rootHull G c (U.image t)).card
  have mz : marked univ len b=0 := by
    have empty : liftQ (∑ i∈(∅ : Finset (Fin q)),b i)*term ((∅ : Finset (Fin q)).card-1) (len ∅)=0 := by simp [liftQ]
    unfold marked
    have erased:=sum_erase_add ((univ : Finset (Fin q)).powerset) (fun U => liftQ (∑ i∈U,b i)*term (U.card-1) (len U)) (mem_powerset.mpr (empty_subset _))
    simp only [empty,add_zero,powerset_univ] at erased ⊢
    rw [erased]
    ext i j
    have cell:=MedianCells.weighted G ht t c hd np N hn a obs (fun k u => ((term k u).coeff i).coeff j)
    simpa only [Polynomial.finsetSum_coeff,liftQ,Polynomial.coeff_C_mul,Polynomial.coeff_zero,b,len] using cell
  have vanish:=arbitrary_core_centered_tip_incidence_rank G ht t hd c np b bi mz
  intro x; by_contra h
  obtain ⟨i,hit⟩:=supp x h
  exact h ((congrArg a ((hn i x).mp hit)).trans (vanish i))
end MedianLayer

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct TerminalHubGeometry MedianLayer in
theorem fixed_core_two_centroid_distances_nearest_one_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1)
    (strict : ∀ p,G.Adj c p → 2*(labels t (side G c p)).card<q)
    (two : ∀ k u,∃ m n,∀ z∈TerminalCutDeck.earlyHistories G t 1 k u,MedianCuts.extension G t c z=m ∨ MedianCuts.extension G t c z=n)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) : ∀ x,a x=0 := by
  exact MedianLayer.recovered G ht t hd c np a inv supp (MedianCuts.rows G ht t c strict 1 a zero_ two)
