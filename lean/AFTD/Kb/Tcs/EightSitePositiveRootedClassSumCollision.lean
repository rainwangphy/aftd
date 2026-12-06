import AFTD.Prelude
import AFTD.Kb.Tcs.TwoMassConnectedDeckDeterminesRootedSubsetClassSums
import AFTD.Kb.Tcs.EightSiteConnectedMassDeckCollision
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.FixedCorePositiveConnectedSubsetMassBoundaryDeck
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TreeTwoPointHullCard

/-!
# eight_site_positive_rooted_class_sum_collision

Topic: graphs   Node: 4a1806bf46c4

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Appendix F.1 (root-mass-class sums) and Proposition 4.5.

Two eleven-label allocations with only positive weights one and two on the same eight-site unit tree have equal Appendix F.1 rooted-subset polynomial sums in every root mass class, but different full leaf-order laws.
-/

open Finset SimpleGraph CorePercolation EightSiteTripod
namespace BinaryTripod
def a11 : Fin 11 → Fin 8 := ![0,1,1,2,2,3,4,5,5,6,7]
def b11 : Fin 11 → Fin 8 := ![0,0,1,1,2,3,4,5,6,6,7]
def binaryRecords (w : Fin 11 → Fin 8) : Multiset (ℕ×ℕ×ℕ) :=
  ∑ C : Finset (Fin 8), if convex C then {(C.card,rim C,charge w C)} else 0

private theorem connected_iff (C : Finset (Fin 8)) : (graph.induce (C : Set (Fin 8))).Connected ↔ convex C=true := by
  simp only [convex,decide_eq_true_eq]
  constructor
  · intro h
    let r := Classical.choice h.nonempty
    refine ⟨⟨r.val,r.property⟩,?_⟩
    intro u hu v hv x cond
    apply tree_connected_interval tree h hu hv
    simpa only [dist_table] using cond
  · rintro ⟨hn,h⟩
    have eq : tree_metric_hull graph C=C := by
      apply Subset.antisymm _ (tree_metric_hull_extensive ..)
      intro x hx
      obtain ⟨u,hu,v,hv,cond⟩ := tree_metric_hull_mem.mp hx
      exact h u hu v hv x (by simpa only [dist_table] using cond)
    rw [←eq]
    exact tree_metric_hull_connected tree hn

private theorem value (w : Fin 11 → Fin 8) (k l c : ℕ) :
    (binaryRecords w).count (k,l,c)=connectedDeck graph w k l c := by
  classical
  have boundary_size (C : Finset (Fin 8)) : (boundary graph C).card=rim C := by
    apply congrArg Finset.card
    ext y; simp [rim,mem_boundary,graph]
  simp only [binaryRecords,Multiset.count_sum',connectedDeck,card_filter]
  apply sum_congr rfl; intro C _
  simp only [connected_iff,boundary_size]
  by_cases yes : convex C=true
  · simp [yes,Multiset.count_singleton,Prod.mk.injEq,eq_comm]
  · simp [yes]

private theorem two_prefix (f : Fin 3 → Fin 8) :
    coreDrawPrefix f 2={f 0,f 1} := by
  ext x; rw [coreDrawPrefix_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩; fin_cases i <;> simp_all
  · intro h; rcases mem_insert.mp h with rfl|h
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,(mem_singleton.mp h).symm⟩

private theorem three_prefix (f : Fin 3 → Fin 8) :
    coreDrawPrefix f 3={f 0,f 1,f 2} := by
  ext x; rw [coreDrawPrefix_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩; fin_cases i <;> simp
  · intro h; rcases mem_insert.mp h with rfl|h
    · exact ⟨0,by decide,rfl⟩
    · rcases mem_insert.mp h with rfl|h
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨2,by decide,(mem_singleton.mp h).symm⟩

def pairtest (r s t : Fin 8) : Prop := D r s=1 ∧ D r s+D r t+D s t=8
instance (r s t : Fin 8) : Decidable (pairtest r s t) := inferInstanceAs (Decidable (D r s=1 ∧ D r s+D r t+D s t=8))
def threeSize (r s t : Fin 8) : ℕ := (univ.filter (fun x : Fin 8 => ∃ i∈({r,s,t} : Finset (Fin 8)),∃ j∈({r,s,t} : Finset (Fin 8)), D i x+D x j=D i j)).card
private theorem size_eq (r s t : Fin 8) : (tree_metric_hull graph {r,s,t}).card=threeSize r s t := by
  apply congrArg Finset.card; ext x
  simp only [tree_metric_hull_mem,mem_filter,mem_univ,true_and,dist_table]
def signal (w : Fin 11 → Fin 8) : ℕ :=
  ∑ r : Fin 11,∑ s : Fin 11,∑ t : Fin 11,if pairtest (w r) (w s) (w t) then 1 else 0

private theorem signal_value (w : Fin 11 → Fin 8) :
    (∑ g : Fin 3 → Fin 11, if (iidCoreSignature graph (fun i => w (g i))) 2=2 ∧
      (iidCoreSignature graph (fun i => w (g i))) 3=5 then 1 else 0)=signal w := by
  classical
  have cond (f : Fin 3 → Fin 8) : iidCoreSignature graph f 2=2 ∧ iidCoreSignature graph f 3=5 ↔
      pairtest (f 0) (f 1) (f 2) := by
    change (tree_metric_hull graph (coreDrawPrefix f 2)).card=2 ∧ (tree_metric_hull graph (coreDrawPrefix f 3)).card=5 ↔ _
    rw [two_prefix,three_prefix,tree_two_point_hull_card graph tree]
    rw [size_eq,dist_table]
    have table : ∀ r s t : Fin 8,D r s+1=2 ∧ threeSize r s t=5 ↔ pairtest r s t := by decide
    exact table ..
  simp only [cond]
  let test (g : Fin 3 → Fin 11) := if pairtest (w (g 0)) (w (g 1)) (w (g 2)) then 1 else 0
  change (∑ g,test g)=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin 11)) test,Fintype.sum_prod_type]
  apply sum_congr rfl; intro r _
  let test2 (g : Fin 2 → Fin 11) := if pairtest (w r) (w (g 0)) (w (g 1)) then 1 else 0
  change (∑ g,test2 g)=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => Fin 11)) test2,Fintype.sum_prod_type]
  apply sum_congr rfl; intro s _
  let test1 (g : Fin 1 → Fin 11) := if pairtest (w r) (w s) (w (g 0)) then 1 else 0
  change (∑ g,test1 g)=_
  rw [←Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 11)).symm test1]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem checked : (∀ k l c,connectedDeck graph a11 k l c=connectedDeck graph b11 k l c) ∧
    (∀ x,coreLocationWeight a11 x=1 ∨ coreLocationWeight a11 x=2) ∧
    (∀ x,coreLocationWeight b11 x=1 ∨ coreLocationWeight b11 x=2) ∧
    ¬(∀ w,fixed_core_record_count graph a11 w=fixed_core_record_count graph b11 w) := by
  have eq : binaryRecords a11=binaryRecords b11 := by decide
  refine ⟨fun k l c => (value a11 k l c).symm.trans (eq ▸ value b11 k l c),by decide,by decide,?_⟩
  intro law
  let T (f : Fin 4 → ℕ) := if f 2=2 ∧ f 3=5 then 1 else 0
  have h := fixed_core_iid_hull_test_sum graph tree a11 b11 law T
  change (∑ g : Fin 3 → Fin 11,if (iidCoreSignature graph (fun i => a11 (g i))) 2=2 ∧
    (iidCoreSignature graph (fun i => a11 (g i))) 3=5 then 1 else 0)=_ at h
  have ca : signal a11=44 := by decide
  have cb : signal b11=46 := by decide
  exact (by omega : signal a11≠signal b11) ((signal_value a11).symm.trans (h.trans (signal_value b11)))
end BinaryTripod

open Finset SimpleGraph CorePercolation
namespace BinaryTripod
end BinaryTripod

open Finset SimpleGraph CorePercolation BinaryTripod in
theorem eight_site_positive_rooted_class_sum_collision : EightSiteTripod.graph.IsTree ∧
    (∀ x,coreLocationWeight BinaryTripod.a11 x=1 ∨ coreLocationWeight BinaryTripod.a11 x=2) ∧
    (∀ x,coreLocationWeight BinaryTripod.b11 x=1 ∨ coreLocationWeight BinaryTripod.b11 x=2) ∧
    (∀ c k l,RootMask.rootedCell EightSiteTripod.graph BinaryTripod.a11 c k l=
      RootMask.rootedCell EightSiteTripod.graph BinaryTripod.b11 c k l) ∧
    ¬(∀ w,fixed_core_record_count EightSiteTripod.graph BinaryTripod.a11 w=fixed_core_record_count EightSiteTripod.graph BinaryTripod.b11 w) := by
  obtain ⟨dd,aa,bb,ne⟩:=BinaryTripod.checked
  exact ⟨EightSiteTripod.tree,aa,bb,two_mass_connected_deck_determines_rooted_subset_class_sums _ EightSiteTripod.tree _ _ 1 2 (by decide) aa bb dd,ne⟩
