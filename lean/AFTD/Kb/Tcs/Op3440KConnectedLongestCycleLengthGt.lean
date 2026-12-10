import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_k_connected_longest_cycle_length_gt

Topic: graphs   Node: c0a2f0825642

Provenance: helper lemma. Step of the proof of Theorem 1 of arXiv:2612.14683 (Intersection of a longest path and a longest cycle) (c ≥ k + 1), serving OP-3440.

Let k ≥ 2 and let G be a finite simple graph on a vertex type V such that G is k-connected in the sense of simple_graph_is_k_connected G k: k < |V| and for every finite set s of fewer than k vertices the graph induced on the complement of s is connected. If C is a longest cycle of G: a closed walk C : G.Walk w w that is a cycle (C.IsCycle) such that every closed walk D : G.Walk x x at any vertex x that is a cycle has D.length ≤ C.length, then k + 1 ≤ C.length.
-/

lemma op3440_closing_edge_not_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hq : q.IsPath) (hl : 2 ≤ q.length) : s(b, a) ∉ q.edges := by
  intro he
  cases q with
  | nil => simp at hl
  | cons h q' =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hq.2 (h1 ▸ q'.end_mem_support)
      · subst h1
        have hnil := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
        subst hnil
        simp at hl
    · exact hq.2 (SimpleGraph.Walk.snd_mem_support_of_mem_edges q' he)

theorem op3440_k_connected_longest_cycle_length_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    k + 1 ≤ C.length := by
  classical
  obtain ⟨hcard, hconn⟩ := hG
  have hdeg : ∀ a : V, k ≤ (G.neighborFinset a).card := by
    intro a
    by_contra hlt
    rw [not_le] at hlt
    have hc := hconn (G.neighborFinset a) hlt
    have hex : ∃ x, x ∉ G.neighborFinset a ∧ x ≠ a := by
      by_contra hno
      have hno' : ∀ x, x ∉ G.neighborFinset a → x = a := by
        intro x hx
        by_contra hxa
        exact hno ⟨x, hx, hxa⟩
      have hsub : (Finset.univ : Finset V) ⊆ insert a (G.neighborFinset a) := by
        intro x _
        by_cases hx : x ∈ G.neighborFinset a
        · exact Finset.mem_insert_of_mem hx
        · rw [hno' x hx]; exact Finset.mem_insert_self _ _
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ] at h1
      have h2 := Finset.card_insert_le a (G.neighborFinset a)
      omega
    obtain ⟨x, hx, hxa⟩ := hex
    have ha' : a ∈ ((G.neighborFinset a : Set V))ᶜ := by simp
    have hx' : x ∈ ((G.neighborFinset a : Set V))ᶜ := by simpa using hx
    obtain ⟨p⟩ := hc.preconnected ⟨a, ha'⟩ ⟨x, hx'⟩
    have hne : (⟨a, ha'⟩ : ((G.neighborFinset a : Set V)ᶜ : Set V)) ≠ ⟨x, hx'⟩ := by
      intro h
      exact hxa (congrArg Subtype.val h).symm
    obtain ⟨y, hadj, _, _⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
    have hy : G.Adj a y.1 := hadj
    have hy2 := y.2
    simp only [Set.mem_compl_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy2
    exact hy2 hy
  have hbound : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length < Fintype.card V :=
    fun x y Q hQ => hQ.length_lt
  let Pr : ℕ → Prop := fun l => ∃ (x y : V) (Q : G.Walk x y), Q.IsPath ∧ Q.length = l
  have h0 : Pr 0 := ⟨w, w, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hPm : Pr (Nat.findGreatest Pr (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨a, b, P, hP, hPl⟩ := hPm
  have hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length := by
    intro x y Q hQ
    rw [hPl]
    exact Nat.le_findGreatest (hbound x y Q hQ).le ⟨x, y, Q, hQ, rfl⟩
  have hnb : ∀ y, G.Adj a y → y ∈ P.support := by
    intro y hy
    by_contra hny
    have hQ : (SimpleGraph.Walk.cons hy.symm P).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hP, hny⟩
    have h1 := hPmax _ _ _ hQ
    rw [SimpleGraph.Walk.length_cons] at h1
    omega
  set J : Finset ℕ := (Finset.range (P.length + 1)).filter (fun i => G.Adj a (P.getVert i))
    with hJ
  have hJcard : k ≤ J.card := by
    refine le_trans (hdeg a) ?_
    have hsub : G.neighborFinset a ⊆ J.image P.getVert := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hnb y hy)
      rw [Finset.mem_image]
      refine ⟨i, ?_, hi⟩
      rw [hJ, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [hi]; exact hy⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hJ0 : (0 : ℕ) ∉ J := by
    rw [hJ, Finset.mem_filter]
    rintro ⟨_, h⟩
    rw [SimpleGraph.Walk.getVert_zero] at h
    exact G.irrefl h
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hjJ : J.max' hJne ∈ J := Finset.max'_mem _ _
  have hjk : k ≤ J.max' hJne := by
    by_contra hlt
    rw [not_le] at hlt
    have hsub : J ⊆ Finset.Icc 1 (k - 1) := by
      intro i hi
      have h1 : i ≤ J.max' hJne := Finset.le_max' _ _ hi
      have h2 : i ≠ 0 := fun h => hJ0 (h ▸ hi)
      rw [Finset.mem_Icc]; omega
    have h3 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h3
    omega
  generalize J.max' hJne = j at hjJ hjk
  rw [hJ, Finset.mem_filter, Finset.mem_range] at hjJ
  obtain ⟨hjl, hadj⟩ := hjJ
  have hTp : (P.take j).IsPath := hP.take j
  have hTl : (P.take j).length = j := by
    rw [SimpleGraph.Walk.take_length]
    exact min_eq_left (by omega)
  have hcyc : (SimpleGraph.Walk.cons hadj.symm (P.take j)).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hTp, op3440_closing_edge_not_mem_edges _ hTp (by omega)⟩
  have h4 := hCmax _ _ hcyc
  rw [SimpleGraph.Walk.length_cons, hTl] at h4
  omega
