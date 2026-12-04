import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoRefl
import AFTD.Kb.Tcs.GraphRootRehangConnectedSetDifference
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# cut_symmetric_blocks_middle_junction_not_root_minimum

Topic: graphs   Node: 8c2792a267f1

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

For two consecutive blocks with equal rooted counts at their two ends, at least one of the neighboring junctions has strictly fewer connected subsets through it than the middle junction.
-/

section
namespace CutFlower1491
theorem middle (A B h k p q : ℤ) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hh : p < h) (hk : q < k) :
    let M := h+p*(A-1)
    let S := k+q*(B-1)
    A*(h+p*(S-1)) < M*S ∨ B*(k+q*(M-1)) < M*S := by
  dsimp only
  by_cases hab : A ≤ B
  · left
    have hS : A < k+q*(B-1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb),hk,hq,hab]
    have he : (h+p*(A-1))*(k+q*(B-1))-A*(h+p*((k+q*(B-1))-1)) =
        (h-p)*(k+q*(B-1)-A) := by ring
    have hx := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hS)
    omega
  · right
    have hM : B < h+p*(A-1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ha),hh,hp,lt_of_not_ge hab]
    have he : (h+p*(A-1))*(k+q*(B-1))-B*(k+q*((h+p*(A-1))-1)) =
        (k-q)*(h+p*(A-1)-B) := by ring
    have hx := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hM)
    omega

theorem single_positive {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    0 < connected_vertex_subset_count_through G v := by
  classical
  unfold connected_vertex_subset_count_through
  apply Finset.card_pos.mpr
  refine ⟨{v},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton_self _,?_⟩⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨v,Finset.mem_singleton_self _⟩,fun u => ?_⟩
  have he : u=⟨v,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp u.property)
  rw [he]

theorem pair_strict {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) (huv : u≠v) :
    connected_vertex_subset_count_through_two G u v < connected_vertex_subset_count_through G u := by
  classical
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro S hS
    obtain ⟨hu,_,hc⟩ := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hc⟩
  · intro he
    have hc : (G.induce (({u} : Finset V):Set V)).Connected := by
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
      refine ⟨⟨u,Finset.mem_singleton_self _⟩,fun t => ?_⟩
      have hh : t=⟨u,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp t.property)
      rw [hh]
    have h := Finset.ext_iff.mp he {u}
    simp [hc,Ne.symm huv] at h

theorem middle_graph {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (L : SimpleGraph A) (P : SimpleGraph B) (Q : SimpleGraph C) (R : SimpleGraph D)
    (a : A) (u v : B) (s t : C) (b : D)
    (hn : v≠u) (hm : t≠s) (hP : P.Connected) (hQ : Q.Connected)
    (hpre : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hsuf : connected_vertex_subset_count_through Q s=connected_vertex_subset_count_through Q t) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let U := graph_glue_at_root T Q tv s
    let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
    let G := graph_glue_at_root U R ut b
    connected_vertex_subset_count_through G (Sum.inl (Sum.inl (Sum.inl a))) < 
        connected_vertex_subset_count_through G (Sum.inl (Sum.inl tv)) ∨
      connected_vertex_subset_count_through G (Sum.inl ut) < 
        connected_vertex_subset_count_through G (Sum.inl (Sum.inl tv)) := by
  classical
  dsimp only
  let T := graph_glue_at_root L P a u
  let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
  let U := graph_glue_at_root T Q tv s
  let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
  let G := graph_glue_at_root U R ut b
  let X : ℤ := connected_vertex_subset_count_through L a
  let Y : ℤ := connected_vertex_subset_count_through R b
  let H : ℤ := connected_vertex_subset_count_through P u
  let K : ℤ := connected_vertex_subset_count_through Q s
  let p : ℤ := connected_vertex_subset_count_through_two P u v
  let q : ℤ := connected_vertex_subset_count_through_two Q s t
  let M := H+p*(X-1)
  let S := K+q*(Y-1)
  have hA : (connected_vertex_subset_count_through T (Sum.inl a):ℤ)=X*H := by
    dsimp only [T,X,H]
    exact_mod_cast graph_glue_rooted_count_product L P a u
  have hM : (connected_vertex_subset_count_through T tv:ℤ)=M := by
    have h := graph_glue_right_rooted_count_any L P a u v
    simpa only [T,tv,M,X,H,p,graph_glue_right_vertex,dif_neg hn,←hpre] using h
  have hAP : (connected_vertex_subset_count_through_two T (Sum.inl a) tv:ℤ)=X*p := by
    have h := graph_glue_rooted_pair_count L P a a u v hn
    rw [connected_vertex_subset_count_through_two_refl] at h
    dsimp only [T,tv,X,p]
    exact_mod_cast h
  have h0 : (connected_vertex_subset_count_through U (Sum.inl (Sum.inl a)):ℤ)=X*H+X*p*(K-1) := by
    rw [graph_glue_rooted_count,hA,hAP]
  have h1 : (connected_vertex_subset_count_through U (Sum.inl tv):ℤ)=M*K := by
    have h := graph_glue_rooted_count_product T Q tv s
    rw [h,Nat.cast_mul,hM]
  have h2 : (connected_vertex_subset_count_through U ut:ℤ)=K+q*(M-1) := by
    have h := graph_glue_right_rooted_count_any T Q tv s t
    rw [hM,←hsuf] at h
    simpa only [U,ut,graph_glue_right_vertex,dif_neg hm] using h
  have hp0 : (connected_vertex_subset_count_through_two U (Sum.inl (Sum.inl a)) ut:ℤ)=X*p*q := by
    have h := graph_glue_rooted_pair_count T Q tv (Sum.inl a) s t hm
    rw [h,Nat.cast_mul,hAP]
  have hp1 : (connected_vertex_subset_count_through_two U (Sum.inl tv) ut:ℤ)=M*q := by
    have h := graph_glue_rooted_pair_count T Q tv tv s t hm
    rw [connected_vertex_subset_count_through_two_refl] at h
    rw [h,Nat.cast_mul,hM]
  have hleft : (connected_vertex_subset_count_through G (Sum.inl (Sum.inl (Sum.inl a))):ℤ) =
      X*(H+p*(S-1)) := by
    rw [graph_glue_rooted_count,h0,hp0]
    dsimp only [S,Y]
    ring
  have hmid : (connected_vertex_subset_count_through G (Sum.inl (Sum.inl tv)):ℤ)=M*S := by
    rw [graph_glue_rooted_count,h1,hp1]
    dsimp only [S,Y]
    ring
  have hright : (connected_vertex_subset_count_through G (Sum.inl ut):ℤ)=Y*(K+q*(M-1)) := by
    rw [graph_glue_rooted_count_product,Nat.cast_mul,h2]; ring
  have hpP := connected_vertex_subset_count_through_two_pos P u v hP
  have hpQ := connected_vertex_subset_count_through_two_pos Q s t hQ
  have hsp := pair_strict P u v hn.symm
  have hsq := pair_strict Q s t hm.symm
  have h := middle X Y H K p q (by dsimp [X]; have := single_positive L a; omega)
    (by dsimp [Y]; have := single_positive R b; omega) (by dsimp [p]; omega)
    (by dsimp [q]; omega) (by dsimp [p,H]; exact_mod_cast hsp) (by dsimp [q,K]; exact_mod_cast hsq)
  change X*(H+p*(S-1)) < M*S ∨ Y*(K+q*(M-1)) < M*S at h
  rw [←hleft,←hmid,←hright] at h
  exact_mod_cast h
end CutFlower1491
end

theorem cut_symmetric_blocks_middle_junction_not_root_minimum {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (L : SimpleGraph A) (P : SimpleGraph B) (Q : SimpleGraph C) (R : SimpleGraph D)
    (a : A) (u v : B) (s t : C) (b : D)
    (hn : v≠u) (hm : t≠s) (hP : P.Connected) (hQ : Q.Connected)
    (hpre : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hsuf : connected_vertex_subset_count_through Q s=connected_vertex_subset_count_through Q t) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let U := graph_glue_at_root T Q tv s
    let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
    let G := graph_glue_at_root U R ut b
    connected_vertex_subset_count_through G (Sum.inl (Sum.inl (Sum.inl a))) < 
        connected_vertex_subset_count_through G (Sum.inl (Sum.inl tv)) ∨
      connected_vertex_subset_count_through G (Sum.inl ut) < 
        connected_vertex_subset_count_through G (Sum.inl (Sum.inl tv)) := by exact CutFlower1491.middle_graph L P Q R a u v s t b hn hm hP hQ hpre hsuf
