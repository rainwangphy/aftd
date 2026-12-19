import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.TreePartitionExtensionParity
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# tree_partition_boundary_projection

Topic: graphs   Node: 224a876e86d2

Provenance: helper lemma. OP-3798, proposed here for the pinned turn problem. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on exact vertex degrees and arXiv:2304.05299 Theorem 5.17 on the deleted-vertex tree count.

Let G be simple on n at least two vertices with 2n−2 edges. Let S be the edge subsets T for which both T and its complement are spanning trees. There is a map p from pairs of edge subsets T and binary vertex vectors r to edge subsets such that for each T in S, p(T,r) is contained in T with odd-degree set r for every even-sum r, and the incidence vector of p(T,r) is additive on even-sum vectors. For every even-sum r and every binary-field-valued function f of an edge subset, the sum of f(X) over X in S with odd-degree set r equals the sum of f(p(T,r)) over all T in S in the binary field.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3800
namespace Q3798Projection
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma swap (n : 2 ≤ Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (f : Finset G.edgeSet → F) :
    (∑ X ∈ parts G SimpleGraph.IsTree, f X) =
      ∑ T ∈ parts G SimpleGraph.IsTree, ∑ X ∈ T.powerset, f X := by
  have aux (T : Finset G.edgeSet) :
      (∑ X ∈ T.powerset, f X) = ∑ X : Finset G.edgeSet, (if X⊆T then (1:F) else 0)*f X := by
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    rw [show (univ.filter fun X : Finset G.edgeSet => X⊆T)=T.powerset by ext;simp]
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [←sum_mul,tree_partition_extension_parity G n size,ite_mul,one_mul,zero_mul]
  simp

lemma exists_word [Nonempty I] (T : Finset G.edgeSet) (h : (graph G T).IsTree) :
    ∀ r : I → F, (∑ i,r i)=0 → ∃! X : Finset G.edgeSet, X⊆T ∧ bd G (enc X)=r := by
  obtain ⟨a,b⟩ := (trees G _).mp h
  let o := Classical.arbitrary I
  let f : ↥T.powerset → (Out o → F) := fun x => short o (bd G (enc x.val))
  have inj : Function.Injective f := by
    intro x y k
    have q := (short_eq G o (enc x.val) (enc y.val)).mp k
    obtain ⟨S,hs⟩ := card_eq_one.mp a
    have emp : ∅ ∈ (family G).filter (fun c => c⊆T) := by
      simp [even_mem,bd,enc,funext_iff]
    have z : dec (enc x.val+enc y.val) ∈ (family G).filter (fun c => c⊆T) := by
      apply mem_filter.mpr
      refine ⟨(even_mem _ _).mpr ?_,?_⟩
      · rw [enc_dec,bd_add,q,dbl]
      · intro i hi
        by_contra ni
        have hx : i∉x.val := fun m => ni ((mem_powerset.mp x.property) m)
        have hy : i∉y.val := fun m => ni ((mem_powerset.mp y.property) m)
        have l : (enc x.val+enc y.val) i=1 := (mem_filter.mp hi).2
        simp [enc,hx,hy] at l
    rw [hs,mem_singleton] at emp z
    have u := congrArg enc (z.trans emp.symm)
    rw [enc_dec,show enc (∅ : Finset G.edgeSet)=0 by ext;simp [enc]] at u
    exact Subtype.ext (enc_inj (add_right_cancel (u.trans (dbl (enc y.val)).symm)))
  have card : Fintype.card ↥T.powerset=Fintype.card (Out o → F) := by
    rw [Fintype.card_coe,card_powerset,Fintype.card_fun,ZMod.card]
    congr 1
    simp [Out,Fintype.card_subtype_compl,b.symm]
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2
  intro r hr
  obtain ⟨X,hX⟩ := sur (short o r)
  have q : bd G (enc X.val)=r := by
    have e (i) (hi : i≠o) : bd G (enc X.val) i=r i := congrFun hX ⟨i,hi⟩
    funext i
    by_cases hi : i=o
    · subst i
      have t : (∑ i ∈ univ.erase o,bd G (enc X.val) i)=(∑ i ∈ univ.erase o,r i) :=
        sum_congr rfl fun i hi => e i (mem_erase.mp hi).1
      have l := (bd_sum G (enc X.val)).trans hr.symm
      rw [←add_sum_erase _ _ (mem_univ o),←add_sum_erase _ r (mem_univ o),t] at l
      exact add_right_cancel l
    exact e i hi
  refine ⟨X.val,⟨mem_powerset.mp X.property,q⟩,fun Y hY => ?_⟩
  exact congrArg Subtype.val (inj (a₁:=⟨Y,mem_powerset.mpr hY.1⟩) (a₂:=X)
    (congrArg (short o) (hY.2.trans q.symm)))


end
end Q3798Projection

open Q3798Graph Q3798Fourier Q3798Projection in
open scoped Classical in
theorem tree_partition_boundary_projection {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (n : 2≤Fintype.card I)
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I) :
    ∃ p : Finset G.edgeSet → (I → F) → Finset G.edgeSet,
      (∀ T ∈ parts G SimpleGraph.IsTree, ∀ r, (∑ i,r i)=0 →
        p T r ⊆ T ∧ bd G (enc (p T r))=r ∧
        ∀ s, (∑ i,s i)=0 → enc (p T (r+s))=enc (p T r)+enc (p T s)) ∧
      (∀ r, (∑ i,r i)=0 → ∀ f : Finset G.edgeSet → F,
        (∑ X ∈ parts G SimpleGraph.IsTree, if bd G (enc X)=r then f X else 0) =
        ∑ T ∈ parts G SimpleGraph.IsTree, f (p T r)) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let S := parts G SimpleGraph.IsTree
  have a (T : Finset G.edgeSet) (r : I → F) :
      ∃ X : Finset G.edgeSet, T∈S → (∑ i,r i)=0 → X⊆T ∧ bd G (enc X)=r := by
    by_cases h : T∈S ∧ (∑ i,r i)=0
    · obtain ⟨X,u,_⟩ := exists_word G T ((parts_mem _ _ _).mp h.1).1 r h.2
      exact ⟨X,fun _ _ => u⟩
    exact ⟨∅,fun t z => (h ⟨t,z⟩).elim⟩
  choose p hp using a
  have uni (T) (ht : T∈S) (r) (hr : (∑ i,r i)=0) (X) (hx : X⊆T)
      (e : bd G (enc X)=r) : X=p T r :=
    (exists_word G T ((parts_mem _ _ _).mp ht).1 r hr).unique ⟨hx,e⟩ (hp T r ht hr)
  refine ⟨p,?_,?_⟩
  · intro T ht r hr
    obtain ⟨a,b⟩ := hp T r ht hr
    refine ⟨a,b,fun s hs => ?_⟩
    obtain ⟨c,d⟩ := hp T s ht hs
    let Y := dec (enc (p T r)+enc (p T s))
    have h : Y⊆T := by
      intro i hi
      by_contra ni
      have hx : i∉p T r := fun h => ni (a h)
      have hy : i∉p T s := fun h => ni (c h)
      have l : (enc (p T r)+enc (p T s)) i=1 := (mem_filter.mp hi).2
      simp [enc,hx,hy] at l
    rw [←uni T ht (r+s) (by simp [sum_add_distrib,hr,hs]) Y h (by
      rw [show enc Y=_ from enc_dec _,bd_add,b,d])]
    exact enc_dec _
  intro r hr f
  rw [Q3798Projection.swap G n size]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨b,e⟩ := hp T r ht hr
  rw [sum_eq_single_of_mem (p T r) (mem_powerset.mpr b),if_pos e]
  intro X hx ne
  exact if_neg (fun h => ne (uni T ht r hr X (mem_powerset.mp hx) h))
