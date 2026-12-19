import AFTD.Prelude
import AFTD.Kb.Tcs.TreePartitionExtensionParity
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticCycleCountEvenOrOne
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# tree_partition_forest_pins

Topic: graphs   Node: eb779210a2f1

Provenance: original. Related work: OP-3798. Parity under simultaneous boundary and edge prescriptions, developed to test the two orientations of a fixed turn. Experiments 68642 and 68644.

Let G be a finite simple graph on a nonempty vertex set with twice the number of vertices minus two edges. Choose any set A of edges and any binary vertex vector r. The parity of ordered decompositions into spanning trees Y and its complement, with Y avoiding A and with odd-degree vector r, equals the parity of the following even edge sets C of G. After deleting A, each of C and its complement is a forest, meaning it contains exactly one even subset, the empty one. The part of the complement outside A must contain a subset P with odd-degree vector r. Count C once whenever such P exists.
-/

open Finset
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
namespace Q3798ForestPins
open Q3798Graph Q3798Fourier
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

lemma parity (U : Finset G.edgeSet) :
    (Q3798.cnt (family G) U : F) = if Q3798.cnt (family G) U=1 then 1 else 0 := by
  obtain h|h := quartic_cycle_count_even_or_one G (family G) (family_spec G) U
  · simp [Q3798.cnt,h]
  · have z := ZMod.natCast_eq_zero_iff_even.mpr h
    have ne : Q3798.cnt (family G) U≠1 := by
      intro eq
      change (Q3798.cnt (family G) U:F)=0 at z
      simp [eq] at z
    rw [if_neg ne]
    exact z

def joins (U : Finset G.edgeSet) (r : I → F) :=
  univ.filter fun P : Finset G.edgeSet => P⊆U ∧ bd G (enc P)=r

lemma transfer (U : Finset G.edgeSet) (r : I → F) :
    ((joins G U r).card : F) =
    if Q3798.cnt (family G) U=1 ∧ (∃ P : Finset G.edgeSet, P⊆U ∧ bd G (enc P)=r)
    then 1 else 0 := by
  by_cases h : ∃ P : Finset G.edgeSet, P⊆U ∧ bd G (enc P)=r
  · simp only [h,and_true]
    rw [←parity]
    obtain ⟨P,hP,eP⟩ := h
    let g := fun X : Finset G.edgeSet => dec (enc X + enc P)
    have eq (X) : enc (g X)=enc X + enc P := enc_dec _
    have inv (X) : g (g X)=X := by
      apply enc_inj
      rw [eq,eq,add_assoc,dbl,add_zero]
    have sub (X) (hX : X⊆U) : g X ⊆ U := by
      intro i hi
      by_contra ni
      have e := (enc_eq (g X) i).mpr hi
      rw [eq,Pi.add_apply,(enc_zero X i).mpr (fun t => ni (hX t)),
        (enc_zero P i).mpr (fun t => ni (hP t))] at e
      simp at e
    apply congrArg (fun a : ℕ => (a:F))
    unfold Q3798.cnt
    apply card_bij (fun X _ => g X)
    · intro X hX
      obtain ⟨s,k⟩ := (mem_filter.mp hX).2
      rw [mem_filter,even_mem,eq,bd_add,k,eP,dbl]
      exact ⟨rfl,sub X s⟩
    · exact fun X _ Y _ e => Function.LeftInverse.injective inv e
    · intro Y hY
      rw [mem_filter,even_mem] at hY
      refine ⟨g Y,(fun h => mem_filter.mpr ⟨mem_univ _, h⟩) ⟨sub Y hY.2,?_⟩,inv Y⟩
      rw [eq,bd_add,hY.1,eP,zero_add]
  · have e : joins G U r = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun P hP => h ⟨P,(mem_filter.mp hP).2⟩
    simp [e,h]

lemma decomp (Y C : Finset G.edgeSet) :
    bd G (enc (Yᶜ ∩ C)) = bd G (enc C) + bd G (enc (Y ∩ C)) := by
  rw [←bd_add]
  congr 1
  funext e
  by_cases a : e∈Y <;> by_cases b : e∈C <;> simp [enc,a,b] <;> decide

lemma fibre (C A : Finset G.edgeSet) (r : I → F) :
    (∑ Y : Finset G.edgeSet, if Y⊆Aᶜ ∧ bd G (enc Y)=r ∧ Y∩C∈family G then (1:F) else 0) =
    if Q3798.cnt (family G) (C \ A)=1 ∧ Q3798.cnt (family G) (Cᶜ \ A)=1 ∧
      (∃ P : Finset G.edgeSet, P⊆Cᶜ \ A ∧ bd G (enc P)=r) then (1:F) else 0 := by
  let S := univ.filter fun Y : Finset G.edgeSet => Y⊆Aᶜ ∧ bd G (enc Y)=r ∧ Y∩C∈family G
  let B := (family G).filter fun Y => Y ⊆ C \ A
  let J := joins G (Cᶜ \ A) r
  have merge (Y : Finset G.edgeSet) : (Y∩C)∪(Y∩Cᶜ)=Y := by ext; simp; tauto
  have add (Y : Finset G.edgeSet) :
      bd G (enc (Y∩Cᶜ))=bd G (enc Y)+bd G (enc (Y∩C)) := by
    simpa only [inter_comm] using decomp G C Y
  have eq : S.card=(B ×ˢ J).card := by
    apply card_bij (fun Y _ => (Y∩C,Y∩Cᶜ))
    · intro Y hY
      obtain ⟨s,e,k⟩ := (mem_filter.mp hY).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨k,?_⟩,(fun h => mem_filter.mpr ⟨mem_univ _, h⟩) ⟨?_,?_⟩⟩
      · intro i hi
        exact mem_sdiff.mpr ⟨(mem_inter.mp hi).2,mem_compl.mp (s (mem_inter.mp hi).1)⟩
      · intro i hi
        exact mem_sdiff.mpr ⟨(mem_inter.mp hi).2,mem_compl.mp (s (mem_inter.mp hi).1)⟩
      rw [add,e,(even_mem G _).mp k,add_zero]
    · intro Y _ Z _ h
      rw [←merge Y,←merge Z,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
    · rintro ⟨T,P⟩ h
      obtain ⟨hT,hP⟩ := mem_product.mp h
      obtain ⟨t,u⟩ := mem_filter.mp hT
      obtain ⟨p,w⟩ := (mem_filter.mp hP).2
      have te (i) (hi : i∈T) := mem_sdiff.mp (u hi)
      have pe (i) (hi : i∈P) := mem_sdiff.mp (p hi)
      have l : (T∪P)∩C=T := by
        ext i
        have d : i∈P → i∉C := fun h => mem_compl.mp (pe i h).1
        have f : i∈T → i∈C := fun h => (te i h).1
        simp; tauto
      have k : (T∪P)∩Cᶜ=P := by
        ext i
        have d : i∈P → i∉C := fun h => mem_compl.mp (pe i h).1
        have f : i∈T → i∈C := fun h => (te i h).1
        simp; tauto
      refine ⟨T∪P, (fun h => mem_filter.mpr ⟨mem_univ _, h⟩) ⟨?_,?_,l.symm ▸ t⟩,Prod.ext l k⟩
      · intro i hi
        exact mem_compl.mpr ((mem_union.mp hi).elim (fun a => (te i a).2) (fun a => (pe i a).2))
      have z := add (T∪P)
      rw [k,l,w,(even_mem G _).mp t,add_zero] at z
      exact z.symm
  rw [sum_boole,eq,card_product,Nat.cast_mul]
  change (Q3798.cnt (family G) (C \ A) : F) * ((joins G (Cᶜ \ A) r).card : F) = _
  rw [parity,transfer]
  split_ifs <;> first | rfl | simp_all only [zero_mul,mul_zero,one_mul] <;> tauto

end
end Q3798ForestPins

open Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem tree_partition_forest_pins {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : SimpleGraph I) [DecidableRel G.Adj]
    (size : Fintype.card G.edgeSet+2=2*Fintype.card I)
    (A : Finset G.edgeSet) (r : I → F) :
    (∑ Y ∈ parts G SimpleGraph.IsTree, if Y⊆Aᶜ ∧ bd G (enc Y)=r then (1:F) else 0) =
    ∑ C ∈ family G, if Q3798.cnt (family G) (C \ A)=1 ∧
      Q3798.cnt (family G) (Cᶜ \ A)=1 ∧
      (∃ P : Finset G.edgeSet, P⊆Cᶜ \ A ∧ bd G (enc P)=r) then (1:F) else 0 := by
  open Q3798ForestPins in
    have aux (Y : Finset G.edgeSet) :
        (if Y∈parts G SimpleGraph.IsTree then if Y⊆Aᶜ ∧ bd G (enc Y)=r then (1:F) else 0 else 0) =
        ∑ C ∈ family G, if Y⊆Aᶜ ∧ bd G (enc Y)=r ∧ Y∩C∈family G then (1:F) else 0 := by
      by_cases a : Y⊆Aᶜ
      · by_cases b : bd G (enc Y)=r
        · simp only [a,b,true_and,if_true,sum_boole,Q3798Projection.ind G size]
          change _ = ((both G Y).card : F)
          rw [both_count,Nat.cast_mul]
        simp [b]
      simp [a]
    have e := congrArg (fun f : Finset G.edgeSet → F => ∑ Y, f Y) (funext aux)
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_comm (s:=univ) (t:=family G)] at e
    simp_rw [fibre] at e
    exact e
