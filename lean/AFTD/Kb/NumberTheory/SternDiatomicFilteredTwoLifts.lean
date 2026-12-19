import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneDensity
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_filtered_two_lifts

Topic: elementary_number_theory   Node: 6ccda9df0abe

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1. Two uniform residues for eliminating the odd orders of the three-term filter at shift two.

Write M(u,v,r) for the sum of s(i+j+r) over entries i in list u and j in list v, including multiplicity, where s is the diatomic sequence. For each natural k there exist adjacent lists u,v satisfying DiatomicPair.Pair k u v with the following two properties. For w the concatenation of u and v, M(w,w,1)+M(w,w,2) is 2 modulo 4. The sum of M(v,v,r) with weights 1,2,3,2,1 for shifts 4 through 8 is 4 modulo 8.
-/

namespace DiatomicSixteen
set_option maxHeartbeats 4800000
set_option maxRecDepth 3300
set_option linter.unusedSimpArgs false
open DiatomicPair DiatomicOrigin DiatomicCount

def rel15 (u v : List ℕ) : ℤ :=
  2*(DiatomicOrigin.M u u 1+DiatomicOrigin.M u u 2+2*DiatomicOrigin.M u v 1+2*DiatomicOrigin.M u v 2+DiatomicOrigin.M v v 1+DiatomicOrigin.M v v 2-2)

lemma advanceL {u v : List ℕ} (h : Valid u v) (more : (8:ℤ) ∣ rel15 u v) :
    (8:ℤ) ∣ rel15 (E u) (O u v) := by
  apply DiatomicCount.check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 (dvd_mul_of_dvd_right h.h1 (3:ℤ))) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) h.h3) (dvd_mul_of_dvd_right h.h4 (2:ℤ))) h.h6) h.h8) h.h10) h.h11) h.h14) more) (2*DiatomicOrigin.M u u 2+3*DiatomicOrigin.M u u 3+3*DiatomicOrigin.M u u 4+DiatomicOrigin.M u u 5-DiatomicOrigin.M u u 6-3*DiatomicOrigin.M u u 8+DiatomicOrigin.M u v 1-2*DiatomicOrigin.M u v 4+DiatomicOrigin.M v v 1-2*DiatomicOrigin.M v v 3-2*DiatomicOrigin.M v v 6-DiatomicOrigin.M v v 7-6)
  simp only [rel0,rel1,rel2,rel3,rel4,rel5,rel6,rel7,rel8,rel9,rel10,rel11,rel12,rel13,rel14,rel15,ee,oo,eo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma advanceR {u v : List ℕ} (h : Valid u v) (more : (8:ℤ) ∣ rel15 u v) :
    (8:ℤ) ∣ rel15 (O u v) (E v) := by
  apply DiatomicCount.check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 (dvd_mul_of_dvd_right h.h1 (3:ℤ))) (dvd_mul_of_dvd_right h.h2 (2:ℤ))) (dvd_mul_of_dvd_right h.h3 (3:ℤ))) (dvd_mul_of_dvd_right h.h6 (3:ℤ))) h.h8) h.h10) (dvd_mul_of_dvd_right h.h12 (2:ℤ))) (dvd_mul_of_dvd_right more (3:ℤ))) (-DiatomicOrigin.M u u 1-DiatomicOrigin.M u u 2-DiatomicOrigin.M u u 3-DiatomicOrigin.M u u 6-2*DiatomicOrigin.M u u 8-2*DiatomicOrigin.M u v 2+2*DiatomicOrigin.M u v 3-3*DiatomicOrigin.M u v 4+DiatomicOrigin.M v v 1+DiatomicOrigin.M v v 2+2*DiatomicOrigin.M v v 3+3*DiatomicOrigin.M v v 4+DiatomicOrigin.M v v 5-2*DiatomicOrigin.M v v 6+DiatomicOrigin.M v v 8-6)
  simp only [rel0,rel1,rel2,rel3,rel4,rel5,rel6,rel7,rel8,rel9,rel10,rel11,rel12,rel13,rel14,rel15,ee,oo,eo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma init15 : (8:ℤ) ∣ rel15 [0] (E [0]) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  have e9 : sternDiatomic 9=4 := by
    rw [show 9=2*4+1 by rfl,(stern_diatomic_double_pair 4).2]; norm_num [e4,e5]
  have e10 : sternDiatomic 10=3 := by
    exact (stern_diatomic_double_pair 5).1.trans e5
  norm_num [rel15,DiatomicOrigin.M,DiatomicPair.L,S_E,S_add,DiatomicLift.s,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]

lemma obtain16 (k : ℕ) (hk : 1 ≤ k) : ∃ u v, Pair k u v ∧ Valid u v ∧ (8:ℤ) ∣ rel15 u v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k
      exact ⟨_,_,DiatomicPair.start.oddPair,initial,init15⟩
    obtain ⟨u,v,hu,hh,hm⟩ := ih (k/2) (by omega) (by omega)
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
    · exact ⟨_,_,h.symm ▸ hu.evenPair,hh.left,advanceL hh hm⟩
    · exact ⟨_,_,h.symm ▸ hu.oddPair,hh.right,advanceR hh hm⟩

end DiatomicSixteen

theorem stern_diatomic_filtered_two_lifts (k : ℕ) :
    ∃ u v : List ℕ, DiatomicPair.Pair k u v ∧
      (4:ℤ) ∣ DiatomicOrigin.M (u++v) (u++v) 1 + DiatomicOrigin.M (u++v) (u++v) 2 - 2 ∧
      (8:ℤ) ∣ DiatomicOrigin.M v v 4 + 2*DiatomicOrigin.M v v 5 +
        3*DiatomicOrigin.M v v 6 + 2*DiatomicOrigin.M v v 7 + DiatomicOrigin.M v v 8 - 4 := by
  open DiatomicPair DiatomicOrigin DiatomicCount DiatomicSixteen in
    by_cases z : k=0
    · subst k
      refine ⟨[],[0],DiatomicPair.start,?_ , ?_⟩ <;>
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small <;>
        norm_num [DiatomicOrigin.M,DiatomicPair.L,DiatomicLift.s,e0,e1,e2,e3,e4,e5,e6,e7,e8]
    obtain ⟨u,v,hp,hv,hr⟩:=obtain16 k (by omega)
    refine ⟨u,v,hp,?_,?_⟩
    · have expand (i : ℕ) : DiatomicOrigin.M (u++v) (u++v) i=DiatomicOrigin.M u u i+2*DiatomicOrigin.M u v i+DiatomicOrigin.M v v i := by
        have hs : DiatomicOrigin.M v u i=DiatomicOrigin.M u v i := symmetric _ v u
        unfold DiatomicOrigin.M DiatomicPair.L at hs ⊢
        simp only [S_app,S_add]
        linear_combination hs
      rw [expand,expand]
      unfold rel15 at hr
      omega
    have g:=hv.h12
    have j:=hv.h13
    unfold rel12 at g
    unfold rel13 at j
    omega
