import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.RegularBalancedCutRecognition
import AFTD.Kb.Tcs.FixedCoreRecognizableBinaryEdgeReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.V

/-!
# fixed_core_balanced_trivalent_reconstruction

Topic: graphs   Node: 85760b4a617a

Provenance: helper lemma. A case of the fixed-core reconstruction conjecture in arXiv:2612.02091v1, Conjecture 4.4. The original unweighted trivalent reconstruction theorem applies to the valences of the sampled tree; here only its core is trivalent and its attached leaf counts are unrestricted.

Suppose a finite unit tree with at least two vertices has degree one or three at every vertex and has an edge whose two sides contain equally many original core terminals. For any two assignments of m labelled leaves to its sites that each cover the terminals, equality of all original leaf-order subtree-length record counts implies that one core automorphism and a permutation of the attached leaves carry one assignment to the other. Interior and terminal multiplicities are arbitrary.
-/

open Finset SimpleGraph IndexedBranch OrientedTreeSide
namespace CubicEdgeChart

theorem tips_nonempty {V} [DecidableEq V] (T : IndexedBranch.Tree V) : T.tips.Nonempty := by
  induction T with
  | leaf x => exact singleton_nonempty x
  | node x l r hl _ => exact hl.mono subset_union_left

theorem covers {V} [DecidableEq V] (T : IndexedBranch.Tree V) : T.cover T.tips=T.sites := by
  classical
  induction T with
  | leaf x => simp [IndexedBranch.Tree.cover,IndexedBranch.Tree.tips,IndexedBranch.Tree.sites]
  | node x l r hl hr =>
    have t := tips_nonempty (.node x l r)
    have hn : ¬Disjoint (l.tips∪r.tips) (l.tips∪r.tips) :=
      fun h => Finset.disjoint_left.mp h t.choose_spec t.choose_spec
    have le : l.cover (l.tips∪r.tips)=l.cover l.tips :=
      cover_ext _ (fun i hi => ⟨fun _ => hi,fun _ => mem_union_left _ hi⟩)
    have re : r.cover (l.tips∪r.tips)=r.cover r.tips :=
      cover_ext _ (fun i hi => ⟨fun _ => hi,fun _ => mem_union_right _ hi⟩)
    simp only [IndexedBranch.Tree.cover,IndexedBranch.Tree.tips,IndexedBranch.Tree.sites,if_neg hn,le,re,hl,hr]

structure Realizes {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (c p : Fin v)
    (T : IndexedBranch.Tree (Fin v)) : Prop where
  top : T.top=p
  proper : T.proper
  sites : T.sites=side G c p
  tips : T.tips=(side G c p).filter (fun z => G.degree z=1)
  links : ∀ x y,(x,y)∈T.links ↔ x∈side G c p ∧ y∈side G c p ∧ G.Adj x y
  root : p∈tree_metric_hull G T.tips

private theorem no_parent {V} [Fintype V] (G : SimpleGraph V) (p x : V) : p∉side G p x := by
  simp [mem_side]

private theorem join_links {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (c p u w : Fin v) (ec : G.Adj c p) (eu : G.Adj p u) (ew : G.Adj p w)
    (kids : (G.neighborFinset p).erase c={u,w})
    (H : side G c p=insert p (side G p u∪side G p w))
    (L R : IndexedBranch.Tree (Fin v)) (l : Realizes G p u L) (r : Realizes G p w R) (x y : Fin v) :
    (x,y)∈(IndexedBranch.Tree.node p L R).links ↔ x∈side G c p ∧ y∈side G c p ∧ G.Adj x y := by
  have ue := eu.symm
  have we := ew.symm
  have u1 := top_mem G eu
  have w1 := top_mem G ew
  simp only [IndexedBranch.Tree.links,bond,l.top,r.top,mem_union,mem_insert,mem_singleton,Prod.mk.injEq,l.links,r.links]
  constructor
  · rw [H]
    simp only [mem_insert,mem_union]
    rintro ((((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))|⟨h1,h2,e⟩)|⟨h1,h2,e⟩) <;> aesop
  · rintro ⟨hx,hy,xy⟩
    rw [H,mem_insert,mem_union] at hx
    rcases hx with ex|hu|hw
    · subst x
      have yc : y≠c := fun h => no_parent G c p (h ▸ hy)
      have yk : y∈(G.neighborFinset p).erase c := mem_erase.mpr ⟨yc,(G.mem_neighborFinset p y).mpr xy⟩
      rw [kids,mem_insert,mem_singleton] at yk
      tauto
    · by_cases yu : y∈side G p u
      · tauto
      · obtain ⟨rfl,rfl⟩ := crossing_adj G ht eu hu yu xy
        tauto
    · by_cases yw : y∈side G p w
      · tauto
      · obtain ⟨rfl,rfl⟩ := crossing_adj G ht ew hw yw xy
        tauto

private theorem joined {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (c p u w : Fin v) (ec : G.Adj c p) (eu : G.Adj p u) (ew : G.Adj p w) (ne : u≠w)
    (deg : G.degree p=3) (kids : (G.neighborFinset p).erase c={u,w})
    (H : side G c p=insert p (side G p u∪side G p w))
    (L R : IndexedBranch.Tree (Fin v)) (l : Realizes G p u L) (r : Realizes G p w R) :
    Realizes G c p (.node p L R) := by
  classical
  have hd := child_disjoint G ht eu ew ne
  refine ⟨rfl,?_,?_,?_,join_links G ht c p u w ec eu ew kids H L R l r,?_⟩
  · exact ⟨l.sites ▸ no_parent G p u,r.sites ▸ no_parent G p w,l.sites ▸ r.sites ▸ hd,l.proper,r.proper⟩
  · simpa only [IndexedBranch.Tree.sites,l.sites,r.sites] using H.symm
  · rw [H,IndexedBranch.Tree.tips,l.tips,r.tips]
    ext z
    simp only [mem_filter,mem_insert,mem_union]
    by_cases h : z=p
    · subst z; simp [deg]
    · tauto
  · obtain ⟨i,hi⟩ := tips_nonempty L
    obtain ⟨j,hj⟩ := tips_nonempty R
    have iu : i∈side G p u := (l.sites ▸ tip_sites L hi)
    have jw : j∈side G p w := (r.sites ▸ tip_sites R hj)
    have jr : j∈side G u p := by rw [←side_compl G ht eu]; exact mem_compl.mpr (fun h => Finset.disjoint_left.mp hd h jw)
    have dist := distance_across G ht eu iu jr
    have ii := (mem_side ..).mp iu
    exact tree_metric_hull_mem.mpr ⟨i,mem_union_left _ hi,j,mem_union_right _ hj,by omega⟩

theorem exists_chart {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (reg : ∀ x,G.degree x=1 ∨ G.degree x=3) (c p : Fin v) (e : G.Adj c p) :
    ∃ T,Realizes G c p T := by
  classical
  generalize hn : (side G c p).card=n
  induction n using Nat.strong_induction_on generalizing c p with
  | h n ih =>
    have ca : c∈G.neighborFinset p := (G.mem_neighborFinset p c).mpr e.symm
    have kc := card_erase_of_mem ca
    rw [card_neighborFinset_eq_degree] at kc
    have eq := children_partition G ht e
    rcases reg p with dl|di
    · have k : (G.neighborFinset p).erase c=∅ := card_eq_zero.mp (by omega)
      have hs : side G c p={p} := by simpa only [k,biUnion_empty,insert_empty_eq] using eq
      refine ⟨.leaf p,rfl,trivial,hs.symm,?_,?_,?_⟩
      · ext z; simp [IndexedBranch.Tree.tips,hs]; rintro rfl; exact dl
      · intro x y
        simp [IndexedBranch.Tree.links,hs]
        rintro rfl rfl; exact G.irrefl
      · exact tree_metric_hull_extensive G _ (mem_singleton_self p)
    · obtain ⟨u,w,uw,kw⟩ := card_eq_two.mp (by omega : ((G.neighborFinset p).erase c).card=2)
      have adj (z) (hz : z∈({u,w} : Finset _)) : G.Adj p z := (G.mem_neighborFinset p z).mp (mem_erase.mp (kw ▸ hz)).2
      have eu := adj u (mem_insert_self ..)
      have ew := adj w (mem_insert_of_mem (mem_singleton_self _))
      rw [kw,biUnion_insert,singleton_biUnion] at eq
      have smaller (z : Fin v) (hz : side G p z⊆side G p u∪side G p w) : (side G p z).card<n := by
        rw [←hn,eq]
        apply card_lt_card
        refine ssubset_of_subset_of_ne (hz.trans (subset_insert ..)) (fun h => ?_)
        exact no_parent G p z (h ▸ mem_insert_self ..)
      obtain ⟨L,hl⟩ := ih _ (smaller u subset_union_left) p u eu rfl
      obtain ⟨R,hr⟩ := ih _ (smaller w subset_union_right) p w ew rfl
      exact ⟨.node p L R,joined G ht c p u w e eu ew uw di kw eq L R hl hr⟩

end CubicEdgeChart

open CubicEdgeChart in
theorem cubic_tree_oriented_binary_chart {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (reg : ∀ x,G.degree x=1 ∨ G.degree x=3) (c p : Fin v) (e : G.Adj c p) :
    ∃ T,Realizes G c p T := exists_chart G ht reg c p e



open Finset SimpleGraph IndexedBranch OrientedTreeSide CubicEdgeChart SaturatedCutMetric
namespace CubicReconstruct

def labels {v q : ℕ} (t : Fin q ↪ Fin v) (H : Finset (Fin v)) := univ.filter (fun i => t i∈H)

theorem image_labels {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (H : Finset (Fin v)) :
    (labels t H).image t=H.filter (fun x => G.degree x=1) := by
  ext x
  simp only [labels,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,(henum _).mpr ⟨i,rfl⟩⟩
  · rintro ⟨hh,ht⟩
    obtain ⟨i,rfl⟩ := (henum x).mp ht
    exact ⟨i,hh,rfl⟩

theorem Realizes.hull_eq {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p : Fin v} {T : IndexedBranch.Tree (Fin v)} (h : Realizes G c p T) :
    tree_metric_hull G T.tips=side G c p := by
  have geom := geometric G ht T h.proper (fun x y hxy => ((h.links x y).mp hxy).2.2) T.tips (tips_nonempty _) Subset.rfl
  rw [covers,rootHull,h.top,(tree_metric_hull_insert_iff ht).mpr h.root,h.sites] at geom
  exact geom.symm

theorem bridges_graph {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {p c : Fin v} (e : G.Adj p c) {A B : IndexedBranch.Tree (Fin v)}
    (a : Realizes G c p A) (b : Realizes G p c B) (x y : Fin v) : G.Adj x y ↔ (x,y)∈bridges A B := by
  have cm := side_compl G ht e.symm
  simp only [bridges,bond,a.top,b.top,mem_union,mem_insert,mem_singleton,Prod.mk.injEq,a.links,b.links]
  constructor
  · intro xy
    by_cases hx : x∈side G c p
    · by_cases hy : y∈side G c p
      · tauto
      · have cross := crossing_adj G ht e.symm hx hy xy
        tauto
    · have x2 : x∈side G p c := cm ▸ mem_compl.mpr hx
      by_cases hy : y∈side G p c
      · tauto
      · have cross := crossing_adj G ht e x2 hy xy
        tauto
  · rintro (((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨_,_,xy⟩)|⟨_,_,xy⟩) <;> first | assumption | exact e.symm

end CubicReconstruct

open Finset SimpleGraph IndexedBranch OrientedTreeSide CubicEdgeChart SaturatedCutMetric CubicReconstruct in
theorem fixed_core_balanced_trivalent_reconstruction {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (reg : ∀ x,G.degree x=1 ∨ G.degree x=3)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (p c : Fin v) (e : G.Adj p c)
    (balanced : (labels t (side G c p)).card=(labels t (side G p c)).card)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  obtain ⟨A,ra⟩ := exists_chart G ht reg c p e.symm
  obtain ⟨B,rb⟩ := exists_chart G ht reg p c e
  let L := labels t (side G c p)
  let R := labels t (side G p c)
  have la : L.image t=A.tips := (image_labels G t henum _).trans ra.tips.symm
  have lb : R.image t=B.tips := (image_labels G t henum _).trans rb.tips.symm
  have ln : L.Nonempty := (image_nonempty.mp (la ▸ tips_nonempty A))
  have rn : R.Nonempty := (image_nonempty.mp (lb ▸ tips_nonempty B))
  have cm := side_compl G ht e.symm
  have sd : Disjoint (side G c p) (side G p c) := cm ▸ disjoint_compl_right
  have su : side G c p∪side G p c=univ := cm ▸ sup_compl_eq_top
  have ld : Disjoint L R := Finset.disjoint_left.mpr (fun i hi hj => Finset.disjoint_left.mp sd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have lu : L∪R=univ := by ext i; simp [L,R,labels,←cm,Classical.em]
  have hL : tree_metric_hull G (L.image t)=side G c p := la ▸ Realizes.hull_eq G ht ra
  have hR : tree_metric_hull G (R.image t)=side G p c := lb ▸ Realizes.hull_eq G ht rb
  have sep (i) (hi : i∈L) (j) (hj : j∈R) : G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j) :=
    distance_across G ht e.symm (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hp := top_mem G e.symm
  have hc := top_mem G e
  rw [←hL] at hp
  rw [←hR] at hc
  have hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)) := hL ▸ hR ▸ sd
  let P (k n : ℕ) := k=L.card ∧ n=(tree_metric_hull G (L.image t)).card
  have tag (S : Finset (Fin q)) (s : S.Nonempty) := regular_balanced_cut_recognition G ht 3 (by decide) reg t henum p c e L R ln rn lu balanced hp hc hd sep S s
  refine fixed_core_recognizable_binary_edge_reconstruction hv G ht t henum a b ha hb hlaw A B ra.proper rb.proper
    (ra.sites ▸ rb.sites ▸ sd) (ra.sites ▸ rb.sites ▸ su) (bridges_graph G ht e ra rb) L R ln rn ld lu la lb ?_ ?_ hd ?_ P tag
  · rwa [ra.top]
  · rwa [rb.top]
  · simpa only [ra.top,rb.top] using sep
