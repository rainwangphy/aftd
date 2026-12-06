import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePositiveConnectedSubsetMassBoundaryDeck
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# eight_site_connected_mass_deck_collision

Topic: graphs   Node: 299a5cc21b6d

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

Two positive sixteen-label allocations on an eight-site unit tree give identical counts of connected subsets in every size, outer-boundary and mass cell, while their original full leaf-order record histograms differ.
-/

open Finset SimpleGraph CorePercolation
namespace EightSiteTripod

def D : Fin 8 → Fin 8 → ℕ := ![
  ![0,1,2,3,2,1,2,3],
  ![1,0,1,2,1,2,3,4],
  ![2,1,0,1,2,3,4,5],
  ![3,2,1,0,3,4,5,6],
  ![2,1,2,3,0,3,4,5],
  ![1,2,3,4,3,0,1,2],
  ![2,3,4,5,4,1,0,1],
  ![3,4,5,6,5,2,1,0]]
def graph : SimpleGraph (Fin 8) where
  Adj x y := D x y=1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (D x y=1))

private theorem make_walk (x y : Fin 8) : ∃ p : graph.Walk x y,p.length=D x y := by
  by_cases e : x=y
  · subst y
    have eqn : ∀ i : Fin 8, D i i=0 := by decide
    exact ⟨.nil,(eqn x).symm⟩
  · have step : ∀ a b : Fin 8,a≠b → ∃ c,graph.Adj a c ∧ D c b+1=D a b := by decide
    obtain ⟨z,hz,eqn⟩ := step x y e
    obtain ⟨p,hp⟩ := make_walk z y
    exact ⟨p.cons hz,by rw [Walk.length_cons,hp,eqn]⟩
termination_by D x y
decreasing_by omega

theorem dist_table (x y : Fin 8) : graph.dist x y=D x y := by
  have low {v w : Fin 8} (p : graph.Walk v w) : D v w≤p.length := by
    induction p with
    | nil => exact le_of_eq ((by decide : ∀ a : Fin 8,D a a=0) _)
    | cons h p ih =>
      have tr : ∀ a b c : Fin 8,graph.Adj a b → D a c≤D b c+1 := by decide
      exact (tr _ _ _ h).trans (Nat.add_le_add_right ih 1)
  obtain ⟨p,hp⟩ := make_walk x y
  obtain ⟨w,hw⟩ := (show graph.Reachable x y from ⟨p⟩).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ graph.dist_le p) (hw ▸ low w)

theorem tree : graph.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  constructor
  · exact ⟨fun x y => ⟨(make_walk x y).choose⟩⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    decide


def a : Fin 16 → Fin 8 := ![0,0,0,1,1,2,3,3,4,4,5,6,6,6,7,7]

def b : Fin 16 → Fin 8 := ![0,1,1,2,2,2,3,3,4,4,5,5,5,6,7,7]

def convex (C : Finset (Fin 8)) : Bool := decide (C.Nonempty ∧ ∀ u∈C,∀ v∈C,∀ x : Fin 8,
    D u x+D x v=D u v → x∈C)
def rim (C : Finset (Fin 8)) := (univ.filter (fun y : Fin 8 => y∉C ∧ ∃ x∈C, D x y=1)).card
def records (w : Fin 16 → Fin 8) : Multiset (ℕ×ℕ×ℕ) :=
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

private theorem value (w : Fin 16 → Fin 8) (k l c : ℕ) :
    (records w).count (k,l,c)=connectedDeck graph w k l c := by
  classical
  have boundary_size (C : Finset (Fin 8)) : (boundary graph C).card=rim C := by
    apply congrArg Finset.card
    ext y; simp [rim,mem_boundary,graph]
  simp only [records,Multiset.count_sum',connectedDeck,card_filter]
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

def signal (w : Fin 16 → Fin 8) : ℕ :=
  ∑ r : Fin 16,∑ s : Fin 16,∑ t : Fin 16,if w r=w s ∧ D (w r) (w t)=2 then 1 else 0

private theorem signal_value (w : Fin 16 → Fin 8) :
    (∑ g : Fin 3 → Fin 16, if (iidCoreSignature graph (fun i => w (g i))) 2=1 ∧
      (iidCoreSignature graph (fun i => w (g i))) 3=3 then 1 else 0)=signal w := by
  classical
  have cond (f : Fin 3 → Fin 8) : iidCoreSignature graph f 2=1 ∧ iidCoreSignature graph f 3=3 ↔
      f 0=f 1 ∧ D (f 0) (f 2)=2 := by
    change (tree_metric_hull graph (coreDrawPrefix f 2)).card=1 ∧ (tree_metric_hull graph (coreDrawPrefix f 3)).card=3 ↔ _
    rw [two_prefix,three_prefix,tree_two_point_hull_card graph tree]
    by_cases eq : f 0=f 1
    · rw [←eq,insert_idem,tree_two_point_hull_card graph tree]
      simp [dist_table,Nat.add_comm] <;> omega
    · have nz := mt tree.connected.dist_eq_zero_iff.mp eq
      simp [eq,nz]
  simp only [cond]
  let test (g : Fin 3 → Fin 16) := if w (g 0)=w (g 1) ∧ D (w (g 0)) (w (g 2))=2 then 1 else 0
  change (∑ g,test g)=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin 16)) test,Fintype.sum_prod_type]
  apply sum_congr rfl; intro r _
  let test2 (g : Fin 2 → Fin 16) := if w r=w (g 0) ∧ D (w r) (w (g 1))=2 then 1 else 0
  change (∑ g,test2 g)=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => Fin 16)) test2,Fintype.sum_prod_type]
  apply sum_congr rfl; intro s _
  let test1 (g : Fin 1 → Fin 16) := if w r=w s ∧ D (w r) (w (g 0))=2 then 1 else 0
  change (∑ g,test1 g)=_
  rw [←Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 16)).symm test1]
  rfl
end EightSiteTripod

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
open Finset SimpleGraph CorePercolation EightSiteTripod in
theorem eight_site_connected_mass_deck_collision : EightSiteTripod.graph.IsTree ∧ Function.Surjective EightSiteTripod.a ∧ Function.Surjective EightSiteTripod.b ∧
    (∀ k l c,connectedDeck EightSiteTripod.graph EightSiteTripod.a k l c=connectedDeck EightSiteTripod.graph EightSiteTripod.b k l c) ∧
    ¬(∀ w,fixed_core_record_count EightSiteTripod.graph EightSiteTripod.a w=fixed_core_record_count EightSiteTripod.graph EightSiteTripod.b w) := by
  have eq : records a=records b := by decide
  refine ⟨tree,by decide,by decide,fun k l c => (value a k l c).symm.trans (eq ▸ value b k l c),?_⟩
  intro law
  let T (f : Fin 4 → ℕ) := if f 2=1 ∧ f 3=3 then 1 else 0
  have h := fixed_core_iid_hull_test_sum graph tree a b law T
  change (∑ g : Fin 3 → Fin 16,if (iidCoreSignature graph (fun i => a (g i))) 2=1 ∧
    (iidCoreSignature graph (fun i => a (g i))) 3=3 then 1 else 0)=_ at h
  exact (by decide : signal a≠signal b) ((signal_value a).symm.trans (h.trans (signal_value b)))
