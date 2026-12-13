import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoFixedPathsSeventyFour
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_independent_attachment_packing

Topic: graphs   Node: 11d2c9c13ed5

Provenance: helper lemma. Original lemma for OP-3440, arXiv:2612.14683, Conjecture 1. Uses first contacts from op3440_exterior_set_circumference, path padding from op3440_two_fixed_paths_seventy_four and disjoint_paths_avoiding_small_cuts.

In a finite simple k-connected graph, k ≥ 2, let P and R be paths of maximum length between their respective prescribed pairs of distinct endpoints. Let S be the common vertices and |S| < k. Suppose each subset of S containing no two vertices consecutive along R has size at most n. Then there are max(k−n,0) pairwise vertex-disjoint paths from P outside S to R outside S, each meeting P only at its starting vertex and R only at its final vertex.
-/

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y : V}
  {P : G.Walk a b} {R : G.Walk c d} {k n m r : ℕ} {S A I : Finset V}

omit [Fintype V] in
lemma lone_jump (r : Long R) (hx : x ∉ R.support) {u v : V}
    (ha : u ∈ Gates {x} R) (hb : v ∈ Gates {x} R) :
    pos R v ≠ pos R u+1 := by
  intro he
  have hn : u ≠ v := by intro h; rw [h] at he; omega
  have ht : ∀ w ∈ ({x} : Finset V), w ∉ R.support := by simpa using hx
  have hL : Linked G {x} 0 := by simp [Linked]
  have hj := short_jump ht hL ha hb hn
  have hu := (gate_iff.mp ha).1
  have hv := (gate_iff.mp hb).1
  obtain ⟨l,m,q,hm⟩ := ordered r.1 hu hv (by omega)
  obtain ⟨p,hp,hp',h⟩ := hj
  obtain ⟨h1,h2⟩ := r
  rw [hm] at h1 h2 h he
  have := middle_max h1 h2 hn p hp h
  have := pos_middle h1
  omega

lemma outside_forces_length (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (r : Long R) (hs : k ≤ R.length+1) (hx : x ∉ R.support) :
    2*k ≤ R.length+2 := by
  let B := Gates {x} R
  have ht : ∀ w ∈ ({x} : Finset V), w ∉ R.support := by simpa using hx
  have hL : Linked G {x} 0 := by simp [Linked]
  have hb : k ≤ B.card := gate_size hG r.1 hs ht (singleton_nonempty x)
  obtain ⟨z,q,hq⟩ := padding hG hk d 1
  have hm : ∀ u ∈ B, u ∈ (R.append q).support :=
    fun _ hu => support_subset_support_append_left _ _ (gate_iff.mp hu).1
  have hi : ∀ u ∈ B, ∀ v ∈ B, 2 ≤ span (R.append q) u v := by
    intro u hu v hv
    by_cases hn : u = v
    · subst v
      unfold span
      rw [if_neg (lt_irrefl _),length_append,hq]
      omega
    exact span_pad r q hq.ge (gate_iff.mp hu).1 (gate_iff.mp hv).1 hn (short_jump ht hL hu hv hn)
  have H := span_count hm (fun _ => 2) hi
  simp only [sum_const,smul_eq_mul,length_append,hq] at H
  omega

lemma gate_escape (hG : simple_graph_is_k_connected G k) (r : Long R) (hr : k ≤ R.length+1)
    (hs : ∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, pos R v ≠ pos R u+1) → I.card ≤ n)
    (hw : ∀ u ∈ S, u ∈ R.support)
    (hx : x ∉ R.support) {D : Finset V} (hD : D.card < k-n) (hd : x ∉ D) :
    ∃ y ∈ R.support, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ (S : Set V)ᶜ ∧ v ∉ D := by
  let B := S ∩ Gates {x} R
  have hb : B.card ≤ n := hs _ inter_subset_left
    (fun _ hu _ hv => lone_jump r hx (mem_inter.mp hu).2 (mem_inter.mp hv).2)
  have hsmall : (D ∪ B).card < k := by have := card_union_le D B; omega
  by_contra hh
  have hh' : ({x} : Finset V) ⊆ D ∪ B := by
    apply covers hG r.1 hr hsmall
    intro y hy a p hp
    have he := mem_singleton.mp hp.1
    subst a
    by_contra! ha
    apply hh
    refine ⟨y,(gate_iff.mp hy).1,p,?_⟩
    intro v hv
    have h1 : v ∉ S := by
      intro h
      have he := hp.2 v hv (hw _ h)
      subst v
      exact ha y hv (mem_union_right _ (mem_inter.mpr ⟨h,hy⟩))
    exact ⟨h1,fun h => ha v hv (mem_union_left _ h)⟩
  rcases mem_union.mp (hh' (mem_singleton_self x)) with h|h
  · exact hd h
  exact hx (hw _ (mem_inter.mp h).1)


lemma heavy_links (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (h : Long P) (r : Long R) (hn : a ≠ b) (hn' : c ≠ d)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (ht : S.card < k)
    (hI : ∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, pos R v ≠ pos R u+1) → I.card ≤ n) :
    ∃ (x y : Fin (k - n) → V) (q : ∀ i, G.Walk (x i) (y i)),
      (∀ i, x i ∈ P.support ∧ y i ∈ R.support ∧ x i ∉ S ∧ y i ∉ S ∧ Clean P R (q i)) ∧
      ∀ i j, i ≠ j → (q i).support.Disjoint (q j).support := by
  have hp := enough_vertices hG h hn
  have hr := enough_vertices hG r hn'
  obtain ⟨v,hv⟩ : ∃ v ∈ R.support, v ∉ P.support := by
    by_contra! hh
    have hsub : R.support.toFinset ⊆ S := fun v hv =>
      (hs _).mpr ⟨hh v (List.mem_toFinset.mp hv),List.mem_toFinset.mp hv⟩
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup r.1.support_nodup,length_support] at this
    omega
  have hp' := outside_forces_length hG hk h hp hv.2
  let A := {x | x ∈ P.support}
  let B := {x | x ∈ R.support}
  have hl : ∀ D : Finset V, D.card < k-n → ∃ x ∈ A, ∃ y ∈ B, ∃ p : G.Walk x y,
      ∀ v ∈ p.support, v ∈ (S : Set V)ᶜ ∧ v ∉ D := by
    intro D hD
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ P.support, x ∉ D ∪ S := by
      by_contra! hh
      have he := card_le_card (show P.support.toFinset ⊆ D ∪ S from
        fun u hu => hh u (List.mem_toFinset.mp hu))
      rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support] at he
      have := card_union_le D S
      omega
    have ho : x ∉ R.support := fun hh => hx' (mem_union_right _ ((hs _).mpr ⟨hx,hh⟩))
    exact ⟨x,hx,gate_escape hG r hr hI (fun _ h => ((hs _).mp h).2) ho hD
      (fun hh => hx' (mem_union_left _ hh))⟩
  obtain ⟨f,g,p,hm,hd⟩ := disjoint_paths_avoiding_small_cuts G _ _ _ _ hl
  have hex : ∀ i, ∃ x ∈ A, ∃ y ∈ B, ∃ q : G.Walk x y, q.support ⊆ (p i).support ∧ Clean P R q := by
    intro i
    obtain ⟨hx,hy,-,ht⟩ := hm i
    obtain ⟨x,hu,y,hv,q,hq,hq',-,h1,h2⟩ := time_to_hit (p := p i) hx hy
      (fun v hv h0 h1 => ht v hv ((hs _).mpr ⟨h0,h1⟩))
    exact ⟨x,hu,y,hv,q,hq,hq',h1,h2⟩
  choose x hx y hy q hq using hex
  exact ⟨x,y,q,fun i => ⟨hx i,hy i,
    (hm i).2.2.2 _ ((hq i).1 (q i).start_mem_support),
    (hm i).2.2.2 _ ((hq i).1 (q i).end_mem_support),(hq i).2⟩,
    fun i j hn _ hu hv => hd i j hn ((hq i).1 hu) ((hq j).1 hv)⟩
end OP3440.Fans.Strong

theorem op3440_independent_attachment_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c d : V} (ha : a ≠ b) (hc : c ≠ d)
    (P : G.Walk a b) (hP : P.IsPath) (hm : ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (R : G.Walk c d) (hR : R.IsPath) (hn : ∀ Q : G.Walk c d, Q.IsPath → Q.length ≤ R.length)
    (S : Finset V) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (ht : S.card < k)
    (n : ℕ) (hi : ∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, R.support.idxOf v ≠ R.support.idxOf u + 1) →
      I.card ≤ n) :
    ∃ (x y : Fin (k-n) → V) (p : ∀ i, G.Walk (x i) (y i)),
      (∀ i, x i ∈ P.support ∧ y i ∈ R.support ∧ x i ∉ S ∧ y i ∉ S ∧ (p i).IsPath ∧
        (∀ v ∈ (p i).support, v ∈ P.support → v = x i) ∧
        (∀ v ∈ (p i).support, v ∈ R.support → v = y i)) ∧
      ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support := by
  exact OP3440.Fans.Strong.heavy_links hG hk ⟨hP,hm⟩ ⟨hR,hn⟩ ha hc hs ht hi
