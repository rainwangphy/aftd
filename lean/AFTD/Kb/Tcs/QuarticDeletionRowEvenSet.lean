import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticTwoEdgeDeletionSum
import AFTD.Kb.Tcs.F

/-!
# quartic_deletion_row_even_set

Topic: graphs   Node: 6cc6709182af

Provenance: helper lemma. OP-3798. Follows the three-edge identity https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ and tree-count congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798/ . Compare https://arxiv.org/pdf/2304.05299 Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1.

Let G be a connected simple graph on a finite type I of n at least five vertices, regular of degree four. Fix any vertex v and any edge p. Write M for the number of unordered partitions of the edges of G minus v into two spanning trees on the remaining vertices. For any edge e let D(p,e) be zero if p and e have a common endpoint, including e=p, and otherwise the number of unordered partitions of all edges of G except p,e into two spanning trees on I. Let Y be the set of edges e with D(p,e) congruent to two modulo four. Let S be the set of vertices incident to exactly two edges in Y. Every vertex is incident to an even number of edges in Y. Twice the cardinality of Y is congruent to n times M modulo four. The cardinalities of S and Y have the same parity.
-/

open Finset
set_option maxHeartbeats 5200000
namespace Q3798Sum
open Q3798Graph Q3798Pins Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected) (p : G.edgeSet)

def supportRow : Finset G.edgeSet := univ.filter fun e => removedTrees G p e % 4 = 2

include reg hc in
lemma evenEntry (n : 5 ≤ Fintype.card I) (e : G.edgeSet) :
    removedTrees G p e % 4 = 0 ∨ removedTrees G p e % 4 = 2 := by
  rw [← edgeMass G reg hc p n e]
  have he : 2 ∣ offEdge G reg hc p e :=
    half_even (coding G reg p hc) (fun x => x.val e) (fun _ _ => rfl) n
  omega

include reg hc in
lemma subsetCard (n : 5 ≤ Fintype.card I) (S : Finset G.edgeSet) :
    (∑ e ∈ S, removedTrees G p e) ≡ 2*(S.filter (fun e=>removedTrees G p e%4=2)).card [MOD 4] := by
  have h : (S.filter (fun e=>removedTrees G p e%4=2)).card =
      ∑ e∈S, if removedTrees G p e%4=2 then 1 else (0:ℕ) := by rw [sum_boole,Nat.cast_id]
  rw [h,mul_sum]
  refine Nat.ModEq.sum fun e _ => ?_
  rcases evenEntry G reg hc p n e with he|he <;> simp only [he] <;> exact he

lemma pairWeight (n : 5 ≤ Fintype.card I) (i : I) (f : G.edgeSet) (hf : f∈star G i) :
    (∑ e∈star G i, polarWeight (coding G reg p hc) (fun x => x.val f) (fun x => x.val e)) ≡
    (∑ e∈star G i, (removedTrees G p f + removedTrees G p e)) [MOD 4] := by
  refine Nat.ModEq.sum fun e he => ?_
  have eq := polar (coding G reg p hc) (fun x => x.val f) (fun x => x.val e)
      (fun _ _ => rfl) (fun _ _ => rfl) n
  have h : equalMass G reg p hc f e % 4 = 0 := by
    by_cases ne : f=e
    · subst e
      simp only [equalMass]
      exact Nat.mod_eq_zero_of_dvd (total_four _ n)
    rw [quartic_two_edge_tree_mass G reg hc n p f e ne,removedTrees,
      if_pos (show ∃ j,j∈f.val ∧ j∈e.val from ⟨i,(mem_star _ _ _).mp hf,(mem_star _ _ _).mp he⟩)]
  change _ % 4 = _
  rw [eq]
  have hh := Nat.ModEq.add (Nat.ModEq.add (edgeMass G reg hc p n f)
    (edgeMass G reg hc p n e)) (show equalMass G reg p hc f e ≡ 0 [MOD 4] from h)
  exact hh

include reg hc in
lemma localEven (n : 5 ≤ Fintype.card I) (i : I) :
    Even ((supportRow G p).filter fun e => i∈e.val).card := by
  have sz : (star G i).card = 4 := (card_star G i).trans (reg.degree_eq i)
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (star G i).card by omega)
  let C := coding G reg p hc
  have hz : (∑ e∈star G i, polarWeight C (fun x => x.val f) (fun x => x.val e)) % 4 = 0 := by
    unfold polarWeight
    rw [sum_comm]
    refine Nat.ModEq.sum_zero fun x _ => ?_
    by_cases hx : x.val f ≠ 0
    swap
    · simp only [hx,false_and,if_false,sum_const_zero]
      exact Nat.ModEq.refl _
    have ne : x≠0 := by intro he;subst x; exact hx rfl
    have he : 2 ∣ row C (fun _ => 0) x := by
      by_cases h4 : 4 ∣ row C (fun _ => 0) x
      · exact dvd_trans (by decide : 2 ∣ 4) h4
      have h := row_two C _ x ne h4 (fun _ _ => rfl)
      simp only [row,true_and,h,dvd_refl]
    have hs : ((star G i).filter fun e => x.val f≠0 ∧ x.val e≠0) =
        (dec x.val).filter fun e => i∈e.val := by
      ext e
      simp only [mem_filter,mem_star,dec,mem_univ,true_and, and_iff_right hx,
        and_comm (a:=i∈e.val)]
      exact and_congr ((by decide : ∀ a:F, a≠0 ↔ a=1) _) Iff.rfl
    rw [← sum_filter,hs,sum_const,smul_eq_mul]
    have ev := (family_spec G _).mp (pin_mem G p x).1 i
    exact Nat.modEq_zero_iff_dvd.mpr (mul_dvd_mul (even_iff_two_dvd.mp ev) he)
  have t := pairWeight G reg hc p n i f hf
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at t
  have u := subsetCard G reg hc p n (star G i)
  have h : ((star G i).filter fun e => removedTrees G p e%4=2) =
      ((supportRow G p).filter fun e => i∈e.val) := by
    ext e
    simp [supportRow,mem_star,and_comm]
  rw [h] at u
  rw [even_iff_two_dvd]
  unfold Nat.ModEq at t u
  dsimp only [C] at hz
  omega
end
end Q3798Sum

open Q3798Graph in
open scoped Classical in
theorem quartic_deletion_row_even_set {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (v : I) (p : G.edgeSet) :
    let Y := Finset.univ.filter fun e : G.edgeSet => removedTrees G p e % 4 = 2
    let S := Finset.univ.filter fun i : I => (Y.filter fun e => i∈e.val).card = 2
    Y ∈ family G ∧ 2*Y.card % 4 =
      (Fintype.card I * Nat.card (unord (drop G v) SimpleGraph.IsTree)) % 4 ∧
    S.card % 2 = Y.card % 2 := by
  intro Y S
  have he : Y∈family G := (family_spec G Y).mpr (Q3798Sum.localEven G reg hc p n)
  refine ⟨he,?_,?_⟩
  · rw [← quartic_two_edge_deletion_sum G reg hc n v p]
    exact (Q3798Sum.subsetCard G reg hc p n Finset.univ).symm
  have hp : p∉Y := by
    obtain ⟨a,b,h,_,_⟩ := ends G p
    intro hm
    have h' := (Finset.mem_filter.mp hm).2
    rw [removedTrees,if_pos (show ∃ i,i∈p.val ∧ i∈p.val from ⟨a,by simp [h]⟩)] at h'
    contradiction
  let x : pinned G p := ⟨enc Y,(even_mem G Y).mp he,(enc_zero Y p).mpr hp⟩
  obtain ⟨d,h⟩ := Q3798Sum.countProj G reg hc p x
  have u : dec x.val=Y := dec_enc Y
  have eq : (Finset.univ.filter fun i => (coding G reg p hc).X x i≠0) = S := by
    ext i
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    change proj G reg x.val i ≠ 0 ↔ _
    rw [full_degree G reg x.val (pin_bd G p x),graph_degree,u]
  rw [u,Finset.sum_boole,Nat.cast_id,eq] at h
  omega
