import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op874_two_fourport_graph_is_connected_bridgeless_cubic

Topic: graphs   Node: 9b52b7a09967

Provenance: helper lemma. Two-block maximum-cut uniform-port obstruction for OP-874; experiments 42533, 42535, 42537, 42539 and 42540.

The displayed 32-vertex graph is connected, bridgeless and cubic.
-/

/-- The edge list of the displayed 32-vertex graph. -/
private def op874_edges : Finset (Sym2 (Fin 32)) :=
  {s(0,1),s(0,2),s(0,3),s(1,2),s(1,14),s(2,3),s(3,15),s(4,5),s(4,7),s(4,19),s(5,6),s(5,9),s(6,7),
   s(6,18),s(7,31),s(8,9),s(8,11),s(8,16),s(9,10),s(10,11),s(10,12),s(11,13),s(12,13),s(12,15),
   s(13,14),s(14,15),s(16,17),s(16,19),s(17,18),s(17,30),s(18,19),s(20,21),s(20,22),s(20,23),
   s(21,22),s(21,25),s(22,23),s(23,24),s(24,25),s(24,27),s(25,26),s(26,27),s(26,28),s(27,29),
   s(28,29),s(28,31),s(29,30),s(30,31)}

/-- Boolean adjacency test for the graph on a given edge list. -/
private def op874_adjB (E : Finset (Sym2 (Fin 32))) (u v : Fin 32) : Bool :=
  decide (s(u, v) ∈ E) && decide (u ≠ v)

/-- The Boolean adjacency test agrees with adjacency in `fromEdgeSet`. -/
private lemma op874_adjB_iff (E : Finset (Sym2 (Fin 32))) (u v : Fin 32) :
    (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 32)))).Adj u v ↔ op874_adjB E u v = true := by
  simp [SimpleGraph.fromEdgeSet, Sym2.ToRel, op874_adjB, Bool.and_eq_true]

/-- Boolean adjacency test for the graph with the edge `s(x,y)` deleted. -/
private def op874_adjDel (E : Finset (Sym2 (Fin 32))) (x y : Fin 32) : Fin 32 → Fin 32 → Bool :=
  fun u v => op874_adjB E u v && decide (s(u, v) ≠ s(x, y))

/-- Walk along a list, checking every consecutive pair is an edge. -/
private def op874_pathChk (a : Fin 32 → Fin 32 → Bool) (x : Fin 32) : List (Fin 32) → Bool
  | [] => true
  | v :: t => a x v && op874_pathChk a v t

/-- A Boolean-verified walk yields reachability. -/
private lemma op874_pathChk_sound (Gr : SimpleGraph (Fin 32)) (a : Fin 32 → Fin 32 → Bool)
    (ha : ∀ u v, Gr.Adj u v ↔ a u v = true) :
    ∀ (mid : List (Fin 32)) (x y : Fin 32),
      op874_pathChk a x (mid ++ [y]) = true → Gr.Reachable x y := by
  intro mid
  induction mid with
  | nil =>
    intro x y h
    simp only [List.nil_append, op874_pathChk, Bool.and_true] at h
    exact SimpleGraph.Adj.reachable ((ha x y).mpr h)
  | cons v t ih =>
    intro x y h
    simp only [List.cons_append, op874_pathChk, Bool.and_eq_true] at h
    exact (SimpleGraph.Adj.reachable ((ha x v).mpr h.1)).trans (ih v y h.2)

/-- A spanning tree towards the vertex `0`, given by a parent map. -/
private def op874_par : Fin 32 → Fin 32 :=
  ![0,0,0,0,5,9,5,4,11,8,12,13,15,14,1,3,8,16,17,16,23,25,23,24,27,24,27,29,29,30,17,30]

/-- A distance ranking that strictly decreases along the parent map. -/
private def op874_dist : Fin 32 → Nat :=
  ![0,1,1,1,8,7,8,9,5,6,4,4,3,3,2,2,6,7,8,7,13,13,13,12,11,12,11,10,10,9,8,9]

/-- A parent map with strictly decreasing rank reaches `0`. -/
private lemma op874_reach_zero (Gr : SimpleGraph (Fin 32))
    (hpar : ∀ v : Fin 32, v ≠ 0 → Gr.Adj (op874_par v) v)
    (hlt : ∀ v : Fin 32, v ≠ 0 → op874_dist (op874_par v) < op874_dist v) :
    ∀ v : Fin 32, Gr.Reachable 0 v := by
  have key : ∀ n : Nat, ∀ v : Fin 32, op874_dist v < n → Gr.Reachable 0 v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact SimpleGraph.Reachable.refl 0
      · exact (ih (op874_par v) (by have := hlt v h0; omega)).trans
          (SimpleGraph.Adj.reachable (hpar v h0))
  intro v
  exact key (op874_dist v + 1) v (Nat.lt_succ_self _)

/-- The 48 edges as ordered pairs, orienting every edge of the graph. -/
private def op874_pairs : Finset (Fin 32 × Fin 32) :=
  {(0,1),(0,2),(0,3),(1,2),(1,14),(2,3),(3,15),(4,5),(4,7),(4,19),(5,6),(5,9),(6,7),(6,18),
   (7,31),(8,9),(8,11),(8,16),(9,10),(10,11),(10,12),(11,13),(12,13),(12,15),(13,14),(14,15),
   (16,17),(16,19),(17,18),(17,30),(18,19),(20,21),(20,22),(20,23),(21,22),(21,25),(22,23),
   (23,24),(24,25),(24,27),(25,26),(26,27),(26,28),(27,29),(28,29),(28,31),(29,30),(30,31)}

/-- For each oriented edge, the interior of an explicit path between its ends avoiding it. -/
private def op874_detour (x y : Fin 32) : List (Fin 32) :=
  if (x, y) = (0, 1) then [2]
  else if (x, y) = (0, 2) then [1]
  else if (x, y) = (0, 3) then [2]
  else if (x, y) = (1, 2) then [0]
  else if (x, y) = (1, 14) then [2, 3, 15]
  else if (x, y) = (2, 3) then [0]
  else if (x, y) = (3, 15) then [2, 1, 14]
  else if (x, y) = (4, 5) then [7, 6]
  else if (x, y) = (4, 7) then [5, 6]
  else if (x, y) = (4, 19) then [7, 6, 18]
  else if (x, y) = (5, 6) then [4, 7]
  else if (x, y) = (5, 9) then [4, 19, 16, 8]
  else if (x, y) = (6, 7) then [5, 4]
  else if (x, y) = (6, 18) then [7, 4, 19]
  else if (x, y) = (7, 31) then [4, 19, 16, 17, 30]
  else if (x, y) = (8, 9) then [11, 10]
  else if (x, y) = (8, 11) then [9, 10]
  else if (x, y) = (8, 16) then [9, 5, 4, 19]
  else if (x, y) = (9, 10) then [8, 11]
  else if (x, y) = (10, 11) then [12, 13]
  else if (x, y) = (10, 12) then [11, 13]
  else if (x, y) = (11, 13) then [10, 12]
  else if (x, y) = (12, 13) then [15, 14]
  else if (x, y) = (12, 15) then [13, 14]
  else if (x, y) = (13, 14) then [12, 15]
  else if (x, y) = (14, 15) then [1, 2, 3]
  else if (x, y) = (16, 17) then [19, 18]
  else if (x, y) = (16, 19) then [17, 18]
  else if (x, y) = (17, 18) then [16, 19]
  else if (x, y) = (17, 30) then [16, 19, 4, 7, 31]
  else if (x, y) = (18, 19) then [17, 16]
  else if (x, y) = (20, 21) then [22]
  else if (x, y) = (20, 22) then [21]
  else if (x, y) = (20, 23) then [22]
  else if (x, y) = (21, 22) then [20]
  else if (x, y) = (21, 25) then [20, 23, 24]
  else if (x, y) = (22, 23) then [20]
  else if (x, y) = (23, 24) then [20, 21, 25]
  else if (x, y) = (24, 25) then [23, 20, 21]
  else if (x, y) = (24, 27) then [25, 26]
  else if (x, y) = (25, 26) then [24, 27]
  else if (x, y) = (26, 27) then [25, 24]
  else if (x, y) = (26, 28) then [27, 29]
  else if (x, y) = (27, 29) then [26, 28]
  else if (x, y) = (28, 29) then [26, 27]
  else if (x, y) = (28, 31) then [29, 30]
  else if (x, y) = (29, 30) then [28, 31]
  else if (x, y) = (30, 31) then [29, 28]
  else []

theorem op874_two_fourport_graph_is_connected_bridgeless_cubic :
  let edges : Finset (Sym2 (Fin 32)) := {s(0,1),s(0,2),s(0,3),s(1,2),s(1,14),s(2,3),s(3,15),s(4,5),s(4,7),s(4,19),s(5,6),s(5,9),s(6,7),s(6,18),s(7,31),s(8,9),s(8,11),s(8,16),s(9,10),s(10,11),s(10,12),s(11,13),s(12,13),s(12,15),s(13,14),s(14,15),s(16,17),s(16,19),s(17,18),s(17,30),s(18,19),s(20,21),s(20,22),s(20,23),s(21,22),s(21,25),s(22,23),s(23,24),s(24,25),s(24,27),s(25,26),s(26,27),s(26,28),s(27,29),s(28,29),s(28,31),s(29,30),s(30,31)}
  let G : SimpleGraph (Fin 32) := SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin 32)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ ∀ e : Sym2 (Fin 32), ¬ G.IsBridge e := by
  intro edges G
  have hG : ∀ u v : Fin 32, G.Adj u v ↔ op874_adjB edges u v = true :=
    fun u v => op874_adjB_iff edges u v
  have hparB : ∀ v : Fin 32, v ≠ 0 → op874_adjB edges (op874_par v) v = true := by
    decide +kernel
  have hdist : ∀ v : Fin 32, v ≠ 0 → op874_dist (op874_par v) < op874_dist v := by
    decide +kernel
  have hreach : ∀ v : Fin 32, G.Reachable 0 v :=
    op874_reach_zero G (fun v hv => (hG _ _).mpr (hparB v hv)) hdist
  have hpre : G.Preconnected := fun u v => (hreach u).symm.trans (hreach v)
  have hconn : G.Connected := ⟨hpre⟩
  have hdeg : G.IsRegularOfDegree 3 := by
    show ∀ v : Fin 32, G.degree v = 3
    decide +kernel
  refine ⟨hconn, hdeg, ?_⟩
  intro e
  refine Sym2.ind (fun x y => ?_) e
  have hpairs : ∀ x y : Fin 32, s(x, y) ∈ edges →
      (x, y) ∈ op874_pairs ∨ (y, x) ∈ op874_pairs := by decide +kernel
  have hcert : ∀ x y : Fin 32, (x, y) ∈ op874_pairs →
      op874_pathChk (op874_adjDel edges x y) x (op874_detour x y ++ [y]) = true := by
    decide +kernel
  have hdel : ∀ (x y : Fin 32), ∀ u v : Fin 32,
      (G.deleteEdges {s(x, y)}).Adj u v ↔ op874_adjDel edges x y u v = true := by
    intro x y u v
    have h1 : s(u, v) ∉ ({s(x, y)} : Set (Sym2 (Fin 32))) ↔
        decide (s(u, v) ≠ s(x, y)) = true := by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq]
    rw [SimpleGraph.deleteEdges_adj, hG u v, h1]
    simp only [op874_adjDel, Bool.and_eq_true]
  suffices h : (G.deleteEdges {s(x, y)}).Reachable x y by
    simpa [SimpleGraph.IsBridge] using h
  by_cases hmem : s(x, y) ∈ edges
  · rcases hpairs x y hmem with hp | hp
    · exact op874_pathChk_sound (G.deleteEdges {s(x, y)}) (op874_adjDel edges x y) (hdel x y)
        (op874_detour x y) x y (hcert x y hp)
    · have h2 : (G.deleteEdges {s(y, x)}).Reachable y x :=
        op874_pathChk_sound (G.deleteEdges {s(y, x)}) (op874_adjDel edges y x) (hdel y x)
          (op874_detour y x) y x (hcert y x hp)
      rw [Sym2.eq_swap] at h2
      exact h2.symm
  · have hEq : G.deleteEdges {s(x, y)} = G := by
      ext u v
      rw [SimpleGraph.deleteEdges_adj]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        intro hc
        have hcx : s(u, v) = s(x, y) := by simpa using hc
        have hb : op874_adjB edges u v = true := (hG u v).mp h
        simp only [op874_adjB, Bool.and_eq_true] at hb
        exact hmem (hcx ▸ of_decide_eq_true hb.1)
    rw [hEq]
    exact hpre x y
