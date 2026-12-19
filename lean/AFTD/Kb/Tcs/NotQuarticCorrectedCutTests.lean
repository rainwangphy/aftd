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
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticSeventeenSeparatedSlice
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass

/-!
# not_quartic_corrected_cut_tests

Topic: graphs   Node: 9f6c25ceb360

Provenance: original. Related work: refutes `quartic_corrected_cut_tests`

The statement `quartic_corrected_cut_tests` is false: In the connected quartic graph of quartic_seventeen_separated_slice, the 84 separating decompositions have zero binary second moments for the exhibited pin. These moments vanish for every other pin as well. Thus at b = 1 the corrected cut expression is zero for every permitted choice.
-/

open Q3798Graph Q3798Plane Q3798Fourier Q3798Cross in
open scoped Classical in
theorem not_quartic_corrected_cut_tests : ¬ (∀ {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (ne : e≠f) (b : F), ∃ (p : G.edgeSet) (u : I → P) (j k : G.edgeSet), p∈star G v ∧
      (∀ x : pinned G p, form ((coding G reg p hc).X x) u=x.val e+x.val f) ∧
      let C := coding G reg p hc
      let l := fun x : pinned G p => x.val j
      let r := fun x : pinned G p => x.val k
      (1+b)*cutTest C (fun _ => 0) l r + ∑ i, pairMass C i (u i) l r ≠ 0) := by
  intro h
  obtain ⟨G,d,c,r,m,_,p,e,f,ne,_,hz⟩ := quartic_seventeen_separated_slice
  letI : DecidableRel G.Adj := d
  have n : 5 ≤ Fintype.card (Fin 17) := by decide
  obtain ⟨q,u,j,k,_,hu,bad⟩ := h G r c n 0 m e f ne 1
  apply bad
  refine Eq.trans (quartic_two_pin_omission_transfer G r q c n u 1 j k).symm ?_
  rw [← Equiv.sum_comp (changePin G r p q)]
  refine Eq.trans ?_ (show _ + _ + _ + _ = (0:F) from
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hz j k) (hz j q)) (hz q k))
      (hz q q)).trans (by decide))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := changePin G r p q x
  have val (i : G.edgeSet) : y.val i=x.val i+x.val q := rfl
  have ee : dec y.val ∈ parts G tour ↔ dec x.val ∈ parts G tour := by
    rcases (by decide : ∀ a : F, a=0 ∨ a=1) (x.val q) with w|w
    · have eq : y.val = x.val := funext fun i => (val i).trans (by rw [w,add_zero])
      rw [eq]
    have eq : dec y.val = (dec x.val)ᶜ := by
      apply enc_inj
      rw [enc_dec,enc_compl,enc_dec]
      funext i
      rw [val,w,add_comm]
    rw [eq,parts_mem,parts_mem,compl_compl,and_comm]
  have test : form ((coding G r q c).X y) u=x.val e+x.val f := by
    rw [hu,val,val,add_add_add_comm,show x.val q + x.val q=0 from
      (by decide : ∀ a:F,a+a=0) _,add_zero]
  change (if dec y.val ∈ parts G tour ∧ form ((coding G r q c).X y) u=1 then
    y.val j*y.val k else 0) = _
  simp only [ee,test,val]
  split <;> ring
