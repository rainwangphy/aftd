import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_disjoint_replacement_sum

Topic: graphs   Node: 3d3b7cc5dc50

Provenance: helper lemma. Campaign on OP-3440, arXiv:2612.14683, Section 2. Quantitative version of the first exchange on several disjoint subpaths of two paths with bounded deficits. Compare op3440_parallel_track_separation.

In a simple graph let P be a simple path from s to t. For each index i of a finite set I take a subpath M_i of P in either orientation from u_i to a distinct vertex v_i and a simple path N_i with the same ends meeting P only at its ends. Suppose the M_i are pairwise vertex-disjoint and so are the N_i. There exists a simple path Q from s to t with length plus the sum of lengths of M_i equal to the length of P plus the sum of lengths of N_i.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
set_option maxHeartbeats 1600000

lemma replace_subwalk_forward {P : G.Walk a b} (hp : P.IsPath)
    {m n : G.Walk x y} (hne : x ≠ y) (hm : m.IsSubwalk P) (hn : n.IsPath)
    (hf : ∀ z ∈ n.support, z ∈ P.support → z = x ∨ z = y) :
    ∃ Q : G.Walk a b, Q.IsPath ∧ Q.length + m.length = P.length + n.length ∧
      (∀ z ∈ Q.support, z ∈ P.support ∨ z ∈ n.support) ∧
      ∀ {s t : V} (q : G.Walk s t), q.IsSubwalk P → m.support.Disjoint q.support →
        q.IsSubwalk Q := by
  obtain ⟨l,r,rfl⟩ := hm
  have h1 := hp.of_append_left
  have hh : (l.append n).IsPath := by
    apply join h1.of_append_left hn
    intro z hz hw
    rcases hf z hw (by simp [mem_support_append_iff,hz]) with h0|rfl
    · exact h0
    · exact (h1.ne_of_mem_support_of_append hne.symm hz m.end_mem_support rfl).elim
  refine ⟨(l.append n).append r,join hh hp.of_append_right ?_,by simp; omega,?_,?_⟩
  · intro z hz hw
    by_contra hzy
    apply hp.ne_of_mem_support_of_append hzy _ hw rfl
    rcases (mem_support_append_iff _ _).mp hz with hz|hz
    · exact support_subset_support_append_left _ _ hz
    · have h0 := (hf z hz (by simp [mem_support_append_iff,hw])).resolve_right hzy
      subst z
      exact support_subset_support_append_left l m l.end_mem_support
  · intro z hz
    simp only [mem_support_append_iff] at hz ⊢
    tauto
  · intro s t q hq hd
    rw [isSubwalk_iff_support_isInfix, support_append,
      support_append_eq_support_dropLast_append, List.append_assoc] at hq ⊢
    rcases infix_skip hq (support_ne_nil _) hd with h|h
    · exact h.trans (List.prefix_append _ _).isInfix
    · exact h.trans ((List.suffix_append _ _).trans (List.suffix_append _ _)).isInfix

lemma replace_subwalk_once {P : G.Walk a b} (hp : P.IsPath)
    {m n : G.Walk x y} (hne : x ≠ y) (hm : m.IsSubwalk P ∨ m.reverse.IsSubwalk P)
    (hn : n.IsPath) (hf : ∀ z ∈ n.support, z ∈ P.support → z = x ∨ z = y) :
    ∃ Q : G.Walk a b, Q.IsPath ∧ Q.length + m.length = P.length + n.length ∧
      (∀ z ∈ Q.support, z ∈ P.support ∨ z ∈ n.support) ∧
      ∀ {s t : V} (q : G.Walk s t), q.IsSubwalk P → m.support.Disjoint q.support →
        q.IsSubwalk Q := by
  rcases hm with hm|hm
  · exact replace_subwalk_forward hp hne hm hn hf
  obtain ⟨Q,hQ,he,hsub,hpres⟩ := replace_subwalk_forward hp hne.symm hm hn.reverse
    (fun z hz hw => (hf z (by simpa using hz) hw).symm)
  exact ⟨Q,hQ,by simpa using he,fun z hz => by simpa using hsub z hz,
    fun q hq hd => hpres q hq (by simpa using hd)⟩
end OP3440
set_option maxHeartbeats 1600000

open Finset in
theorem op3440_disjoint_replacement_sum {V ι : Type*} {G : SimpleGraph V}
    {s t : V} (P : G.Walk s t) (hp : P.IsPath)
    (I : Finset ι) (u v : ι → V) (M N : ∀ i, G.Walk (u i) (v i))
    (hne : ∀ i ∈ I, u i ≠ v i)
    (hm : ∀ i ∈ I, (M i).IsSubwalk P ∨ (M i).reverse.IsSubwalk P)
    (hn : ∀ i ∈ I, (N i).IsPath)
    (hf : ∀ i ∈ I, ∀ x ∈ (N i).support, x ∈ P.support → x = u i ∨ x = v i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (M i).support.Disjoint (M j).support)
    (hd' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (N i).support.Disjoint (N j).support) :
    ∃ Q : G.Walk s t, Q.IsPath ∧
      Q.length + (∑ i ∈ I, (M i).length) = P.length + ∑ i ∈ I, (N i).length := by
  classical
  induction I using Finset.induction_on generalizing P with
  | empty => exact ⟨P,hp,by simp⟩
  | @insert i I hi ih =>
    have hi' := mem_insert_self i I
    obtain ⟨R,hR,len,sub,keep⟩ := OP3440.replace_subwalk_once hp (hne i hi')
      (hm i hi') (hn i hi') (hf i hi')
    have stay (j : ι) (hj : j ∈ I) : (M j).IsSubwalk R ∨ (M j).reverse.IsSubwalk R := by
      have hj' : j ∈ insert i I := mem_insert_of_mem hj
      have hdj := hd i hi' j hj' (by rintro rfl; exact hi hj)
      rcases hm j hj' with e|e
      · exact .inl (keep _ e hdj)
      · exact .inr (keep _ e (by simpa using hdj))
    have avoid (j : ι) (hj : j ∈ I) (z : V) (hz : z ∈ (N j).support) (h : z ∈ R.support) :
        z = u j ∨ z = v j := by
      have hj' : j ∈ insert i I := mem_insert_of_mem hj
      rcases sub z h with h|h
      · exact hf j hj' z hz h
      · exact (hd' i hi' j hj' (by rintro rfl; exact hi hj) h hz).elim
    obtain ⟨Q,hQ,hL⟩ := ih R hR (fun j hj => hne j (mem_insert_of_mem hj)) stay
      (fun j hj => hn j (mem_insert_of_mem hj)) avoid
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj k hk => hd' j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    refine ⟨Q,hQ,?_⟩
    rw [sum_insert hi,sum_insert hi]
    omega
