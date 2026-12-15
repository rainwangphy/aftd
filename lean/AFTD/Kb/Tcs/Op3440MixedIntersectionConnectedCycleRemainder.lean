import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_mixed_intersection_connected_cycle_remainder

Topic: graphs   Node: 4432675d53a1

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1 and Theorem 1. The general bound is proved there through connectivity seven. Compare the single exterior path used in arXiv:2611.07145, Lemma 7. Here every cycle edge inside the same component outside the longest path contributes to one estimate.

Let k be a natural number at least two and G a finite k-connected simple graph. Let P be a longest simple path among all choices of endpoints, and C a longest simple cycle among all basepoints. Suppose that for every two vertices a,b of C outside P there is a walk from a to b in G all of whose vertices lie outside P. This walk may leave C. Then the set of vertices common to P and C has cardinality at least k.
-/

set_option maxHeartbeats 3000000

theorem op3440_mixed_intersection_connected_cycle_remainder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : ∀ a ∈ C.support, a ∉ P.support → ∀ b ∈ C.support, b ∉ P.support →
      ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∉ P.support) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  let S := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have he : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    exact (by simpa using (hs x).symm)
  rw [he]
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ C.support, a ∉ P.support := by
    by_contra! hh
    have hinc : C.dropLast.support.toFinset ⊆ S := by
      intro z hz
      have hz' := (OP3440.mem_dl hC z).mp (List.mem_toFinset.mp hz)
      exact (hs z).mpr ⟨hh z hz',hz'⟩
    have h1 := Finset.card_le_card hinc
    rw [List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,
      SimpleGraph.Walk.length_support,SimpleGraph.Walk.length_dropLast_add_one hC.not_nil] at h1
    have h2 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
    omega
  let X : Set V := {x | ∃ q : G.Walk a x, ∀ z ∈ q.support, z ∉ P.support}
  have hX : X.Nonempty := ⟨a,SimpleGraph.Walk.nil,by simpa using ha'⟩
  have outside (x) (hx : x ∈ X) : x ∉ P.support := by
    obtain ⟨q,hq⟩ := hx
    exact hq _ q.end_mem_support
  have front (x) (hx : x ∈ X) (y) (e : G.Adj x y) (hy : y ∉ X) : y ∈ P.support := by
    by_contra hn
    obtain ⟨q,hq⟩ := hx
    apply hy
    refine ⟨q.concat e,?_⟩
    simpa only [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] using
      (show ∀ z, z ∈ q.support ∨ z = y → z ∉ P.support from
        fun z hz => hz.elim (hq z) (fun he => he.symm ▸ hn))
  have withinX (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ X := by
    obtain ⟨l,hl⟩ := hx
    obtain ⟨r,hr⟩ := hy
    have sub {w} (p : G.Walk a w) (hp : ∀ z ∈ p.support, z ∉ P.support) : ∀ z ∈ p.support, z ∈ X := by
      intro z hz
      obtain ⟨q,t,eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hz
      rw [eq] at hp
      exact ⟨q,fun u hu => hp _ (SimpleGraph.Walk.support_subset_support_append_left _ _ hu)⟩
    refine ⟨l.reverse.append r,?_⟩
    intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1|h1
    · exact sub _ hl _ (by simpa using h1)
    exact sub _ hr _ h1
  have hb := op3440_exterior_cycle_edge_budget G k hk hG P hP hPmax C hC hCmax X hX outside front withinX
  let E := (OP3440.Forest.keep (OP3440.Forest.tour C) X).edgeSet
  let F (x : V) := (C.toSubgraph.neighborSet x).toFinset.image (fun y => s(x,y))
  have hF (x) (hx : x ∈ S) : (F x).card ≤ 2 := by
    apply Finset.card_image_le.trans
    rw [← Set.ncard_eq_toFinset_card']
    exact (hC.ncard_neighborSet_toSubgraph_eq_two ((hs x).mp hx).2).le
  have inc : C.edges.toFinset ⊆ E.toFinset ∪ S.biUnion F := by
    rintro ⟨i,j⟩ hij
    have adj : C.toSubgraph.Adj i j :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp hij)
    have hi := SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj
    have hj := SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj.symm
    by_cases hi' : i ∈ P.support
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,(hs i).mpr ⟨hi',hi⟩,Finset.mem_image.mpr ⟨j,Set.mem_toFinset.mpr adj,rfl⟩⟩)
    by_cases hj' : j ∈ P.support
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,(hs j).mpr ⟨hj',hj⟩,Finset.mem_image.mpr ⟨i,Set.mem_toFinset.mpr adj.symm,Sym2.eq_swap⟩⟩)
    exact Finset.mem_union_left _ (Set.mem_toFinset.mpr
      (show (OP3440.Forest.keep (OP3440.Forest.tour C) X).Adj i j from
        ⟨adj,h a ha ha' i hi hi',h a ha ha' j hj hj'⟩))
  have h1 := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hC.isTrail.edges_nodup,SimpleGraph.Walk.length_edges,
    ← Set.ncard_eq_toFinset_card'] at h1
  have h2 := (Finset.card_biUnion_le (s := S) (t := F)).trans (Finset.sum_le_sum hF)
  rw [Finset.sum_const,smul_eq_mul] at h2
  change E.ncard + 2 * k ≤ C.length at hb
  omega
