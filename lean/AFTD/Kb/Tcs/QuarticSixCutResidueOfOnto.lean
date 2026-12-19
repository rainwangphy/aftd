import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.TreePartitionBoundaryProjection
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticTreeIntersectionCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticFourBitBoundaryTransfer
import AFTD.Kb.Tcs.QuarticTwoPlaneGluing
import AFTD.Kb.Tcs.QuarticRankFourCutMass
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_six_cut_residue_of_onto

Topic: graphs   Node: f605d46ae8fb

Provenance: helper lemma. OP-3798, derived here by splitting the six edges into two triples. Compare the edge-pair parity theorem https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 and the earlier three-deletion congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ .

Let G be a finite connected simple 4-regular graph, v any vertex and S a vertex set with at least three vertices in S and at least three outside. Let h be an injective enumeration by 0 through 5 of exactly the cut edges, meaning that for every edge the number of endpoints in S modulo two is the indicator of membership in the image of h. Write M for the number of unordered partitions of the edges of G minus v into two spanning trees. Suppose that the linear map from even edge sets missing h(0) to four bits given by the two bits at h(1),h(2) and the two differences between the bit at h(3) and the bits at h(4),h(5) is onto. Then M modulo four equals the sum modulo four, over the three pairs from h(0),h(1),h(2), of the numbers of unordered spanning-tree partitions after deleting the two edges of that pair.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4200
namespace Q3798Join
open Finset Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section

open Q3798Graph Q3798Pins
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (S : Finset I) (h : Fin 6 ↪ G.edgeSet)

def ports : pinned G (h 0) →ₗ[F] W where
  toFun := fun x => ((x.val (h 1),x.val (h 2)),
    (x.val (h 3)+x.val (h 4),x.val (h 3)+x.val (h 5)))
  map_add' := fun x y => Prod.ext rfl (Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _))
  map_smul' := by intro c x;rcases (by decide : ∀ c:F,c=0 ∨ c=1) c with rfl|rfl <;> simp

def Cut : Prop := ∀ e : G.edgeSet, (∑ i ∈ S, if i∈e.val then (1:F) else 0)=
    if ∃ j,h j=e then 1 else 0

lemma cutValue (cut : Cut G S h) (z : G.edgeSet → F) :
    (∑ i ∈ S,bd G z i)=z (h 0)+z (h 1)+z (h 2)+z (h 3)+z (h 4)+z (h 5) := by
  have q (i : I) : bd G z i=∑ e : G.edgeSet,(if i∈e.val then (1:F) else 0)*z e := by
    simp only [bd,Q3798Graph.star,sum_filter,ite_mul,one_mul,zero_mul]
  simp_rw [q]
  rw [sum_comm]
  simp_rw [←sum_mul]
  unfold Cut at cut
  simp only [cut,ite_mul,one_mul,zero_mul]
  have g : (∑ e : G.edgeSet, if ∃ j,h j=e then z e else 0)=∑ j,z (h j) := by
    rw [←sum_filter]
    symm
    apply sum_bij (fun j _=>h j)
    · exact fun j _=>mem_filter.mpr ⟨mem_univ _,j,rfl⟩
    · exact fun _ _ _ _ e=>h.injective e
    · intro e r
      obtain ⟨j,rfl⟩ := (mem_filter.mp r).2
      exact ⟨j,mem_univ _,rfl⟩
    · intros;rfl
  rw [g]
  simp [Fin.sum_univ_succ,add_assoc]

lemma portsIso (cut : Cut G S h) :
    SideIso (coding G reg (h 0) hc) (fun i : S=>i.val) (ports G h) := by
  intro x y
  have z (u : pinned G (h 0)) :
      u.val (h 1)+u.val (h 2)+u.val (h 3)+u.val (h 4)+u.val (h 5)=0 := by
    simpa [pin_bit,pin_bd] using (cutValue G S h cut u.val).symm
  change (∑ i : S,det (Q3798Graph.proj G reg x.val i.val)
      (Q3798Graph.proj G reg y.val i.val))=_
  simp_rw [local_det G reg _ _ (pin_bd _ _ _) (pin_bd _ _ _)]
  rw [Finset.sum_coe_sort S (fun i=>bd G (x.val*y.val) i),cutValue G S h cut]
  simp only [Pi.mul_apply,pin_bit,zero_mul,zero_add]
  exact (by decide +kernel : ∀ a b c d e f g j k l:F,
      a+b+c+d+e=0 → f+g+j+k+l=0 →
      a*f+b*g+c*j+d*k+e*l=om ((a,b),(c+d,c+e)) ((f,g),(j+k,j+l))) _ _ _ _ _ _ _ _ _ _ (z x) (z y)

lemma cover_cut : Function.Bijective (Sum.elim (fun i : S=>i.val) (fun i : ↥(Sᶜ)=>i.val)) := by
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (mem_compl.mp b.property ((show a.val=b.val from e) ▸ a.property)).elim
    · exact (mem_compl.mp a.property ((show b.val=a.val from e.symm) ▸ b.property)).elim
    exact congrArg Sum.inr (Subtype.ext e)
  intro i
  by_cases t : i∈S
  · exact ⟨.inl ⟨i,t⟩,rfl⟩
  exact ⟨.inr ⟨i,mem_compl.mpr t⟩,rfl⟩

lemma mass_tree (n : 5≤Fintype.card I) (p : G.edgeSet) (i v : I) :
    mass (coding G reg p hc) i=Nat.card (unord (drop G v) SimpleGraph.IsTree) := by
  have ha : 0<(star G v).card := by rw [card_star,reg.degree_eq];decide
  obtain ⟨q,hq⟩ := card_pos.mp ha
  rw [masses _ n i v,←quartic_deleted_root_mass G reg q hc v hq n]
  change _ = (∑ x : pinned G q, ∑ y, if (coding G reg q hc).X x v=0 ∧
    (coding G reg q hc).X y v=0 ∧ compat ((coding G reg q hc).X x) ((coding G reg q hc).X y)
      then (1:D) else 0)
  conv => rhs; rw [←Equiv.sum_comp (changePin G reg p q)]
  unfold mass bucket
  refine sum_congr rfl fun x _=>?_
  conv => rhs; rw [←Equiv.sum_comp (changePin G reg p q)]
  by_cases t : (coding G reg p hc).X x v=0 <;> simp [change_proj,t]

lemma eqCountD {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (p : G.edgeSet) (hc : G.Connected) (e f : G.edgeSet) (ef : e≠f) (n : 5≤Fintype.card I) :
    Q3798Join.count (coding G reg p hc) (fun x=>x.val e=x.val f)=(removedTrees G e f:D) := by
  have t := mass_mod G reg p hc e f ef n
  have r := (ZMod.natCast_eq_natCast_iff _ _ 4).mpr (show Nat.ModEq 4 _ _ from t)
  simp only [equalMass,edges,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at r
  refine Eq.trans ?_ r
  refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
  split_ifs <;> rfl

end
end Q3798Join

open Q3798Graph Q3798Join Q3798Plane Q3798Fourier in
open scoped Classical in
theorem quartic_six_cut_residue_of_onto {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (v : I) (S : Finset I) (h : Fin 6 ↪ G.edgeSet)
    (a : 3≤S.card) (b : 3≤Sᶜ.card) (cut : Cut G S h)
    (onto : Function.Surjective (ports G h)) :
    Nat.card (unord (drop G v) SimpleGraph.IsTree)%4 =
      (removedTrees G (h 0) (h 1) + removedTrees G (h 0) (h 2) + removedTrees G (h 1) (h 2))%4 := by
  have n : 5≤Fintype.card I := by rw [Finset.card_compl] at b;omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have g := quartic_rank_four_cut_mass (coding G reg (h 0) hc) (fun j:S=>j.val)
    (fun j:↥(Sᶜ)=>j.val) (ports G h) (by rw [Fintype.card_coe];exact a) (by rw [Fintype.card_coe];exact b)
    (cover_cut S) (portsIso G reg hc S h cut) onto ⟨i,hi⟩
  have q (j : Fin 6) : (fun x : pinned G (h 0)=>x.val (h j)=0)=
      (fun x : pinned G (h 0)=>x.val (h 0)=x.val (h j)) := by
    funext x;rw [pin_bit];exact propext eq_comm
  change mass (coding G reg (h 0) hc) i=Q3798Join.count (coding G reg (h 0) hc) (fun x:pinned G (h 0)=>x.val (h 1)=0)+
      Q3798Join.count (coding G reg (h 0) hc) (fun x:pinned G (h 0)=>x.val (h 2)=0)+
      Q3798Join.count (coding G reg (h 0) hc) (fun x:pinned G (h 0)=>x.val (h 1)=x.val (h 2)) at g
  rw [mass_tree G reg hc n _ _ v,q,q,
    eqCountD G reg _ hc _ _ (h.injective.ne (by decide)) n,
    eqCountD G reg _ hc _ _ (h.injective.ne (by decide)) n,
    eqCountD G reg _ hc _ _ (h.injective.ne (by decide)) n,←Nat.cast_add,←Nat.cast_add] at g
  exact (ZMod.natCast_eq_natCast_iff _ _ 4).mp g
