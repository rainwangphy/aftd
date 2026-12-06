import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePinnedInteriorSiteRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_single_nearest_anchor_orbit_rank

Topic: graphs   Node: b6b8e020108e

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On every positive nearest-terminal distance layer, if the nearest terminals of the nonzero signed sites lie in one automorphism orbit, diagonal one-time anchored hull counts already force all automorphism-invariant signed site weights to vanish. The underlying unit tree can have arbitrary valences and unary chains.
-/

open Finset SimpleGraph Polynomial SaturatedSide OrientedTreeSide
namespace AnchorOrbit
variable {v q : ℕ}
noncomputable def measure (G : SimpleGraph (Fin v)) (r x : Fin v) (U : Finset (Fin v)) :=
  (tree_metric_hull G (insert r (insert x U))).card

noncomputable def polynomial (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (r x : Fin v) : SaturatedSide.Code :=
  ∑ U∈((MarkedSites.tips G).erase r).powerset,term U.card (measure G r x U)

noncomputable def signedAt (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (d : ℕ) (a : Fin v → ℚ) (r : Fin v) :=
  ∑ x : Fin v,if G.dist x r=d then StoppedDescent.constQ (a x)*polynomial G r x else 0

theorem iso_dist (G : SimpleGraph (Fin v)) (ht : G.IsTree) (e : G ≃g G) (x y : Fin v) :
    G.dist (e x) (e y)=G.dist x y := by
  obtain ⟨w,hw⟩ := (ht.connected x y).exists_walk_length_eq_dist
  obtain ⟨z,hz⟩ := (ht.connected (e x) (e y)).exists_walk_length_eq_dist
  exact le_antisymm (by simpa [hw] using SimpleGraph.dist_le (w.map e.toHom))
    (by simpa [hz] using SimpleGraph.dist_le (z.map e.symm.toHom))

theorem transport (G : SimpleGraph (Fin v)) (ht : G.IsTree) (e : G ≃g G) (r x : Fin v) (U : Finset (Fin v)) :
    measure G (e r) (e x) (U.image e)=measure G r x U := by
  have hull (S : Finset (Fin v)) : tree_metric_hull G (S.image e)=(tree_metric_hull G S).image e := by
    ext x
    obtain ⟨y,rfl⟩:=e.surjective x
    rw [e.injective.mem_finset_image,tree_metric_hull_mem,tree_metric_hull_mem]
    constructor
    · rintro ⟨u,hu,w,hw,h⟩
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hw
      exact ⟨i,hi,j,hj,by simpa only [iso_dist G ht e] using h⟩
    · rintro ⟨i,hi,j,hj,h⟩
      exact ⟨e i,mem_image_of_mem _ hi,e j,mem_image_of_mem _ hj,by simpa only [iso_dist G ht e] using h⟩
  unfold measure
  rw [←image_insert,←image_insert,hull,card_image_of_injective _ e.injective]

theorem invariant (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (a : Fin v → ℚ)
    (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (e : G ≃g G) (d : ℕ) (r : Fin v) :
    signedAt G d a (e r)=signedAt G d a r := by
  classical
  have labels : (MarkedSites.tips G).erase (e r)=((MarkedSites.tips G).erase r).image e := by
    ext y
    obtain ⟨z,rfl⟩:=e.surjective y
    simp only [e.injective.mem_finset_image,mem_erase,e.injective.ne_iff,MarkedSites.tips,mem_filter,mem_univ,true_and,e.degree_eq]
  have local_ (x : Fin v) : polynomial G (e r) (e x)=polynomial G r x := by
    unfold polynomial
    rw [labels,powerset_image,sum_image (fun _ _ _ _ h => image_injective e.injective h)]
    simp only [card_image_of_injective _ e.injective,transport G ht e]
  unfold signedAt
  rw [←e.toEquiv.sum_comp (fun x : Fin v => if G.dist x (e r)=d then StoppedDescent.constQ (a x)*polynomial G (e r) x else 0)]
  apply sum_congr rfl
  intro x _
  change (if G.dist (e x) (e r)=d then StoppedDescent.constQ (a (e x))*polynomial G (e r) (e x) else 0)=_
  rw [iso_dist G ht e,inv,local_]

theorem separate (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (a : Fin v → ℚ)
    (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (d : ℕ)
    (hom : ∀ r∈MarkedSites.tips G,∀ t∈MarkedSites.tips G,
      (∃ x,a x≠0 ∧ G.dist x r=d) → (∃ x,a x≠0 ∧ G.dist x t=d) → ∃ e : G ≃g G,e r=t)
    (zero_ : ∑ r∈MarkedSites.tips G,signedAt G d a r=0) (r : Fin v) (hr : r∈MarkedSites.tips G) :
    signedAt G d a r=0 := by
  classical
  let act (t : Fin v):=∃ x,a x≠0 ∧ G.dist x t=d
  let T := (MarkedSites.tips G).filter act
  have null (t : Fin v) (hn : ¬act t) : signedAt G d a t=0 := by
    apply sum_eq_zero
    intro x _
    by_cases eq : G.dist x t=d
    · have zero : a x=0 := by_contra (fun h => hn ⟨x,h,eq⟩)
      simp [eq,zero,StoppedDescent.constQ]
    · simp [eq]
  by_cases active : act r
  · have non : T.Nonempty:=⟨r,mem_filter.mpr ⟨hr,active⟩⟩
    have sum : ∑ j∈T,signedAt G d a j=0 := by
      rw [←zero_,sum_filter]
      apply sum_congr rfl
      intro j _
      change (if act j then signedAt G d a j else 0)=_
      by_cases h : act j
      · rw [if_pos h]
      · rw [if_neg h,null j h]
    have same (j) (hj : j∈T) : signedAt G d a j=signedAt G d a r := by
      obtain ⟨e,he⟩:=hom r hr j (mem_filter.mp hj).1 active (mem_filter.mp hj).2
      exact he ▸ invariant G ht a inv e d r
    rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at sum
    exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast (card_pos.mpr non).ne')
  · exact null r active
end AnchorOrbit

open Finset SimpleGraph Polynomial SaturatedSide OrientedTreeSide
namespace AnchorOrbit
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

private theorem size_eq {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (i : Fin q) (x : Fin v) (U : Finset (Fin q)) : TerminalCutDeck.anchoredHull G t x i U=measure G (t i) x (U.image t) := by
  unfold TerminalCutDeck.anchoredHull measure
  rw [rooted_hull G ht _ (t i) (mem_insert_self ..)]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_insert,mem_image,core_interval_mem]
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · exact ⟨x,Or.inr (Or.inl rfl),h⟩
    · exact ⟨t j,Or.inr (Or.inr ⟨j,hj,rfl⟩),h⟩
  · rintro ⟨y,(rfl|rfl|⟨j,hj,rfl⟩),h⟩
    · rw [SimpleGraph.dist_self] at h
      have hz := ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (t i) z=0)
      rw [←hz]; simp
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,h⟩

private theorem diagonal {L : Type*} [DecidableEq L] (U : Finset L) (H : Finset L → ℕ) (k u : ℕ)
    (hk : U.card=k) (hu : H U=u) : (U.powerset.filter (fun S => S.card=k ∧ H S=u)).card=1 := by
  have ee : U.powerset.filter (fun S => S.card=k ∧ H S=u)={U} := by
    ext S
    simp only [mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨sub,card,_⟩; exact eq_of_subset_of_card_le sub (by omega)
    · rintro rfl; exact ⟨Subset.rfl,hk,hu⟩
  rw [ee,card_singleton]

private theorem count_at {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (x : Fin v) (d k u : ℕ) : TerminalCutDeck.count G t x d k k u u=
      ∑ i : Fin q,if G.dist x (t i)=d then
        ∑ U∈((univ : Finset (Fin q)).erase i).powerset,
          if U.card=k ∧ TerminalCutDeck.anchoredHull G t x i U=u then 1 else 0 else 0 := by
  classical
  unfold TerminalCutDeck.count
  apply sum_congr rfl; intro i _
  by_cases dist : G.dist x (t i)=d
  · simp only [if_pos dist]
    apply sum_congr rfl; intro U _
    by_cases h : U.card=k ∧ TerminalCutDeck.anchoredHull G t x i U=u
    · simp only [if_pos h]; exact diagonal U _ k u h.1 h.2
    · simp only [if_neg h]
  · simp [dist]

theorem raw_polynomial {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a : Fin v → ℚ) (d : ℕ)
    (zero_ : ∀ k u,∑ x,a x*(TerminalCutDeck.count G t x d k k u u : ℚ)=0) :
    ∑ r∈MarkedSites.tips G,signedAt G d a r=0 := by
  classical
  let O (i : Fin q):=(univ : Finset (Fin q)).erase i
  let H (x : Fin v) (i : Fin q) (U : Finset (Fin q)):=TerminalCutDeck.anchoredHull G t x i U
  have tipset : MarkedSites.tips G=univ.image t := by ext y; simp [MarkedSites.tips,hd]
  have others (i : Fin q) : (MarkedSites.tips G).erase (t i)=(O i).image t := by
    rw [tipset]; exact (Finset.image_erase t.injective univ i).symm
  have po (i : Fin q) (x : Fin v) : polynomial G (t i) x=∑ U∈(O i).powerset,term U.card (H x i U) := by
    unfold polynomial
    rw [others,powerset_image,sum_image (fun _ _ _ _ eq => image_injective t.injective eq)]
    apply sum_congr rfl; intro U _
    rw [card_image_of_injective _ t.injective,←size_eq G ht t]
  let K := (range (q+1)) ×ˢ (range (v+1))
  have member (x : Fin v) (i : Fin q) (U : Finset (Fin q)) : (U.card,H x i U)∈K := by
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr; have := card_le_univ U; simp only [Fintype.card_fin] at this; omega
    · apply mem_range.mpr
      change ((univ : Finset (Fin v)).filter _).card < v+1
      have h := card_filter_le (s := (univ : Finset (Fin v))) (p := fun z => G.dist (t i) z+G.dist z x=G.dist (t i) x ∨ ∃ j∈U,G.dist (t i) z+G.dist z (t j)=G.dist (t i) (t j))
      simpa only [card_univ,Fintype.card_fin,Nat.lt_succ_iff] using h
  let cell (x : Fin v) (i : Fin q) (U : Finset (Fin q)) (z : ℕ×ℕ) :=
    if G.dist x (t i)=d ∧ U.card=z.1 ∧ H x i U=z.2 then StoppedDescent.constQ (a x)*term z.1 z.2 else 0
  have one (x : Fin v) (i : Fin q) (U : Finset (Fin q)) :
      (if G.dist x (t i)=d then StoppedDescent.constQ (a x)*term U.card (H x i U) else 0)=∑ z∈K,cell x i U z := by
    rw [sum_eq_single (U.card,H x i U)]
    · simp [cell]
    · rintro ⟨k,u⟩ _ ne
      by_cases h : U.card=k ∧ H x i U=u
      · exact (ne (Prod.ext h.1.symm h.2.symm)).elim
      · change (if G.dist x (t i)=d ∧ U.card=k ∧ H x i U=u then _ else _)=_
        rw [if_neg (fun co => h co.2)]
    · exact fun no => (no (member x i U)).elim
  have bucket (z : ℕ×ℕ) : ∑ x,∑ i,∑ U∈(O i).powerset,cell x i U z=0 := by
    have eq := congrArg (fun b : ℚ => StoppedDescent.constQ b*term z.1 z.2) (zero_ z.1 z.2)
    simp only [count_at,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_sum,mul_zero,mul_one,
      StoppedDescent.constQ,map_sum,map_zero,sum_mul,ite_mul,zero_mul] at eq
    rw [←eq]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro i _
    by_cases dist : G.dist x (t i)=d
    · simp only [if_pos dist,map_sum,sum_mul]
      apply sum_congr rfl; intro U _
      by_cases hit : U.card=z.1 ∧ H x i U=z.2
      · simp only [cell,dist,true_and,hit,if_true,StoppedDescent.constQ,H] at *
      · simp only [cell,dist,true_and,hit,if_false,StoppedDescent.constQ,H,map_zero,zero_mul] at *
    · simp [cell,dist]
  rw [tipset,sum_image (fun _ _ _ _ eq => t.injective eq)]
  unfold signedAt
  simp_rw [po,mul_sum]
  rw [sum_comm]
  have push (x) (i : Fin q) : (if G.dist x (t i)=d then ∑ U∈(O i).powerset,StoppedDescent.constQ (a x)*term U.card (H x i U) else 0)=
    ∑ U∈(O i).powerset,if G.dist x (t i)=d then StoppedDescent.constQ (a x)*term U.card (H x i U) else 0 := by
    by_cases h : G.dist x (t i)=d <;> simp [h]
  simp_rw [push,one]
  simp_rw [sum_comm (t:=K)]
  exact sum_eq_zero (fun z _ => bucket z)
end AnchorOrbit

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide
namespace PendantGeometry
variable {v q : ℕ}
theorem twig (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {r p} (e : G.Adj r p) (l : G.degree r=1) : side G p r={r} := by
  have sz:=card_erase_of_mem ((G.mem_neighborFinset r p).mpr e)
  rw [card_neighborFinset_eq_degree,l] at sz
  have ee : (G.neighborFinset r).erase p=∅ := card_eq_zero.mp (by omega)
  simpa only [ee,biUnion_empty,insert_empty_eq] using children_partition G ht e.symm

theorem within (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {r p} (e : G.Adj r p) (l : G.degree r=1) (x : Fin v) : x∈side G r p ↔ x≠r := by
  rw [←side_compl G ht e.symm,twig G ht e l,mem_compl,mem_singleton]

theorem alphabet (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {r p} (e : G.Adj r p) (l : G.degree r=1) :
    MarkedSites.localSet G (MarkedSites.tips G) r p=(MarkedSites.tips G).erase r := by
  ext x
  rw [MarkedSites.localSet,mem_inter,mem_erase,within G ht e l]
  exact and_comm

theorem labels_eq (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) {i : Fin q} {p} (e : G.Adj (t i) p) (l : G.degree (t i)=1) :
    CubicReconstruct.labels t (side G (t i) p)=univ.erase i := by
  ext j
  simp only [CubicReconstruct.labels,mem_filter,mem_univ,true_and,mem_erase,and_true,within G ht e l,t.injective.ne_iff]

theorem add_tip (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {r p} (e : G.Adj r p) (l : G.degree r=1) (U : Finset (Fin v)) (ne : U.Nonempty) (miss : r∉U) :
    (tree_metric_hull G (insert r U)).card=(rootHull G p U).card+1 := by
  have sub : U⊆side G r p := by
    intro x hx; exact (within G ht e l x).mpr (fun eq => miss (eq ▸ hx))
  have inside := ReducedSide.hull_inside G ht e (insert_subset (top_mem G e) sub)
  have rt : r∉rootHull G p U:=fun h => ((within G ht e l r).mp (inside h)) rfl
  have sing : rootHull G r {r}={r} := by
    unfold rootHull; rw [insert_eq_of_mem (mem_singleton_self _)]
    ext x
    simp only [tree_metric_hull_mem,mem_singleton,exists_eq_left,SimpleGraph.dist_self]
    exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist r x=0)).symm,by rintro rfl; simp⟩
  have cut:=split G ht p r e.symm U {r} ne (singleton_nonempty r) (fun x hx y hy => by
    rw [mem_singleton.mp hy,SimpleGraph.dist_self,add_zero]
    exact (mem_side ..).mp (sub hx))
  rw [sing,union_singleton,union_singleton] at cut
  rw [cut,card_insert_of_notMem rt]
end PendantGeometry

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide
namespace AnchorOrbit
variable {v q : ℕ}
theorem pinned (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (a : Fin v → ℚ) (d : ℕ) (pos : 0<d) (r p : Fin v) (edge : G.Adj r p) (tip : G.degree r=1)
    (invariant : ∀ (e : G ≃g G),e r=r → ∀ x,a (e x)=a x)
    (support : ∀ x,a x≠0 → x∉MarkedSites.tips G)
    (zero_ : signedAt G d a r=0) (x : Fin v) (dist : G.dist x r=d) : a x=0 := by
  classical
  let w (y : Fin v) := if G.dist y r=d then a y else 0
  let C:=side G r p \ MarkedSites.tips G
  have inv (e : G ≃g G) (er : e r=r) (x : Fin v) : w (e x)=w x := by
    have hd : G.dist (e x) r=G.dist x r:=by simpa only [er] using iso_dist G ht e x r
    simp [w,hd,invariant e er]
  have factor (y : Fin v) (hy : y∈C) : polynomial G r y=MarkedSites.z*MarkedSites.forced G r p y := by
    unfold polynomial MarkedSites.forced
    rw [PendantGeometry.alphabet G ht edge tip,mul_sum]
    apply sum_congr rfl
    intro U hU
    have different := (PendantGeometry.within G ht edge tip y).mp (mem_sdiff.mp hy).1
    have miss : r∉insert y U := by
      simp only [mem_insert,not_or]
      exact ⟨different.symm,fun h => notMem_erase r _ (mem_powerset.mp hU h)⟩
    rw [measure,PendantGeometry.add_tip G ht edge tip _ (insert_nonempty ..) miss]
    simp only [MarkedSites.z,term,pow_succ,Polynomial.C_mul,pow_zero,one_mul,pow_one]
    ring
  have outside (y : Fin v) (hy : y∉C) : w y=0 := by
    by_contra h
    have hit : G.dist y r=d ∧ a y≠0 := by
      by_cases he : G.dist y r=d <;> simp [w,he] at h ⊢
      exact h
    have ne : y≠r := by rintro rfl; rw [SimpleGraph.dist_self] at hit; omega
    exact hy (mem_sdiff.mpr ⟨(PendantGeometry.within G ht edge tip y).mpr ne,support y hit.2⟩)
  have inj : ∑ y∈C,StoppedDescent.constQ (w y)*MarkedSites.forced G r p y=0 := by
    have mult : MarkedSites.z*(∑ y∈C,StoppedDescent.constQ (w y)*MarkedSites.forced G r p y)=0 := by
      rw [mul_sum,←zero_]
      unfold signedAt
      have tr (y : Fin v) : (if G.dist y r=d then StoppedDescent.constQ (a y)*polynomial G r y else 0)=
          StoppedDescent.constQ (w y)*polynomial G r y := by by_cases eq : G.dist y r=d <;> simp [w,eq,StoppedDescent.constQ]
      simp_rw [tr]
      rw [←sum_subset (subset_univ C) (fun j _ hj => by simp [outside j hj,StoppedDescent.constQ])]
      apply sum_congr rfl; intro y hy; rw [factor y hy]; ring
    exact (mul_eq_zero.mp mult).resolve_left (by simp [MarkedSites.z,term])
  by_contra non
  have ne : x≠r := by rintro rfl; rw [SimpleGraph.dist_self] at dist; omega
  have wx:=fixed_core_pinned_interior_site_rank G ht r p edge w inv inj x
    (mem_sdiff.mpr ⟨(PendantGeometry.within G ht edge tip x).mpr ne,support x non⟩)
  exact non (by simpa [w,dist] using wx)
end AnchorOrbit

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide AnchorOrbit in
theorem fixed_core_single_nearest_anchor_orbit_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (d : ℕ) (pos : 0<d)
    (a : Fin v → ℚ) (invariant : ∀ (e : G ≃g G) x,a (e x)=a x)
    (support : ∀ x,a x≠0 → (∀ i,d≤G.dist x (t i)) ∧ ∃ i,G.dist x (t i)=d)
    (orbit : ∀ i j,(∃ x,a x≠0 ∧ G.dist x (t i)=d) → (∃ x,a x≠0 ∧ G.dist x (t j)=d) →
      ∃ e : G ≃g G,e (t i)=t j)
    (zero_ : ∀ k u,∑ x,a x*(TerminalCutDeck.count G t x d k k u u : ℚ)=0) : ∀ x,a x=0 := by
  have total:=raw_polynomial G ht t hd a d zero_
  have hom (r) (hr : r∈MarkedSites.tips G) (s) (hs : s∈MarkedSites.tips G) :
      (∃ x,a x≠0 ∧ G.dist x r=d) → (∃ x,a x≠0 ∧ G.dist x s=d) → ∃ e : G ≃g G,e r=s := by
    obtain ⟨i,rfl⟩:=(hd r).mp (mem_filter.mp hr).2
    obtain ⟨j,rfl⟩:=(hd s).mp (mem_filter.mp hs).2
    exact orbit i j
  have nonTip (y : Fin v) (hw : a y≠0) : y∉MarkedSites.tips G := by
    intro hy
    obtain ⟨i,ei⟩:=(hd y).mp (mem_filter.mp hy).2
    have h:=(support y hw).1 i
    rw [ei,SimpleGraph.dist_self] at h
    omega
  intro x
  by_contra h
  obtain ⟨i,di⟩:=(support x h).2
  have tip:=(hd (t i)).mpr ⟨i,rfl⟩
  obtain ⟨p,ep,_⟩:=degree_eq_one_iff_existsUnique_adj.mp tip
  exact h (pinned G ht a d pos (t i) p ep tip (fun e _ => invariant e) nonTip
    (separate G ht a invariant d hom total (t i) (mem_filter.mpr ⟨mem_univ _,tip⟩)) x di)
