import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphTrianglePackingNumber
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Vertices

/-!
# complete_four_partite_t_t_t_1_triangle_packing_le

Topic: graphs   Node: 7db9b9d71d15

Provenance: helper lemma. arXiv:2612.26692 Proposition 5.1

For every natural number t, the triangle packing number of the complete 4-partite graph with part sizes t, t, t, 1 is at most t^2 + ⌊t / 2⌋.
-/

/-- Neighbor count in the complete 4-partite graph, written as a sum over the other parts. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_formula (t : ℕ)
    (x : (i : Fin 4) × Fin (![t, t, t, 1] i)) :
    ((SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))).neighborFinset x).card =
      (Finset.univ.filter (fun i : Fin 4 => i ≠ x.1)).sum (fun i => ![t,t,t,1] i) := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  simp only [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj]
  let s : Finset (Fin 4) := Finset.univ.filter (fun i => i ≠ x.1)
  have hfilter : (Finset.univ.filter (fun y : (i : Fin 4) × Fin (![t, t, t, 1] i) => x.1 ≠ y.1))
      = s.sigma (fun i => (Finset.univ : Finset (Fin (![t,t,t,1] i)))) := by
    ext y; simp [s, ne_comm]
  rw [hfilter, Finset.card_sigma]
  simp [s]

/-- A vertex in one of the first three parts has degree `2*t+1`. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_lt3 (t : ℕ)
    (x : (i : Fin 4) × Fin (![t, t, t, 1] i)) (hx : x.1 ≠ 3) :
    ((SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))).neighborFinset x).card = 2*t+1 := by
  rw [complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_formula]
  rcases x with ⟨i, y⟩
  fin_cases i
  · rw [Finset.sum_filter, Fin.sum_univ_four]; simp; ring
  · rw [Finset.sum_filter, Fin.sum_univ_four]; simp; ring
  · rw [Finset.sum_filter, Fin.sum_univ_four]; simp; ring
  · exact absurd rfl hx

/-- The vertex in the fourth part has degree `3*t`. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_eq3 (t : ℕ)
    (x : (i : Fin 4) × Fin (![t, t, t, 1] i)) (hx : x.1 = 3) :
    ((SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))).neighborFinset x).card = 3*t := by
  rw [complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_formula]
  rcases x with ⟨i, y⟩
  simp only at hx
  subst i
  rw [Finset.sum_filter, Fin.sum_univ_four]
  simp
  ring

/-- The fourth part has one vertex. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_apex_unique (t : ℕ)
    (x : (i : Fin 4) × Fin (![t, t, t, 1] i)) (hx : x.1 = 3) :
    x = (⟨(3 : Fin 4), (⟨0, by simp⟩ : Fin (![t, t, t, 1] 3))⟩ :
      (i : Fin 4) × Fin (![t, t, t, 1] i)) := by
  rcases x with ⟨i, y⟩
  simp only at hx
  subst i
  have hyval : y.val = 0 := by
    have h := y.isLt
    simp at h
    omega
  have hy : y = (⟨0, by simp⟩ : Fin (![t, t, t, 1] 3)) := Fin.ext hyval
  subst hy
  rfl

/-- There are exactly `3*t` vertices in the first three parts. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_first_three_card (t : ℕ) :
    (Finset.univ.filter (fun x : (i : Fin 4) × Fin (![t, t, t, 1] i) => x.1 ≠ 3)).card = 3*t := by
  let s : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => i ≠ 3)
  have hfilter : (Finset.univ.filter (fun x : (i : Fin 4) × Fin (![t, t, t, 1] i) => x.1 ≠ 3))
      = s.sigma (fun i => (Finset.univ : Finset (Fin (![t,t,t,1] i)))) := by
    ext x; simp [s]
  rw [hfilter, Finset.card_sigma]
  simp [s]
  rw [Finset.sum_filter, Fin.sum_univ_four]
  simp
  ring

/-- In an edge-disjoint triangle family, twice the number of triangles through a vertex is
at most its degree. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_count_two_le_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (Finset V))
    (htri : ∀ s ∈ T, G.IsNClique 3 s)
    (hpw : (T : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (x : V) :
    2 * (T.filter (fun s => x ∈ s)).card ≤ (G.neighborFinset x).card := by
  let B : Finset (Finset V) := T.filter (fun s => x ∈ s)
  let N : Finset V := G.neighborFinset x
  have hbound : ∀ y ∈ N, (B.filter (fun s => y ∈ s)).card ≤ 1 := by
    intro y hy
    rw [Finset.card_le_one]
    intro s hs u hu
    have hxN : x ≠ y := by
      have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
      exact SimpleGraph.ne_of_adj G hadj
    by_contra hsu
    have hsB : s ∈ B := (Finset.mem_filter).mp hs |>.1
    have hy_s : y ∈ s := (Finset.mem_filter).mp hs |>.2
    have huB : u ∈ B := (Finset.mem_filter).mp hu |>.1
    have hy_u : y ∈ u := (Finset.mem_filter).mp hu |>.2
    have hxs : x ∈ s := (Finset.mem_filter).mp hsB |>.2
    have hxu : x ∈ u := (Finset.mem_filter).mp huB |>.2
    have hsT : s ∈ T := (Finset.mem_filter).mp hsB |>.1
    have huT : u ∈ T := (Finset.mem_filter).mp huB |>.1
    have hp := hpw hsT huT hsu
    have hpair_sub : ({x, y} : Finset V) ⊆ s ∩ u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [hxs, hxu]
      · simp [hy_s, hy_u]
    have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxN
    have : 2 ≤ (s ∩ u).card := by
      rw [← hcard]
      exact Finset.card_le_card hpair_sub
    omega
  have hsumle := Finset.sum_card_inter_le (s := N) (B := B) (n := 1) hbound
  have hterm : ∀ s ∈ B, (N ∩ s).card = 2 := by
    intro s hs
    have hsT : s ∈ T := (Finset.mem_filter).mp hs |>.1
    have hx_s : x ∈ s := (Finset.mem_filter).mp hs |>.2
    have hsN : G.IsNClique 3 s := htri s hsT
    have hinter : N ∩ s = s.erase x := by
      ext y
      rw [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hyN, hy_s⟩
        refine ⟨?_, hy_s⟩
        have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hyN
        exact (SimpleGraph.ne_of_adj G hadj).symm
      · rintro ⟨hyx, hy_s⟩
        refine ⟨?_, hy_s⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hsN.isClique hx_s hy_s (Ne.symm hyx)
    rw [hinter, Finset.card_erase_of_mem hx_s, hsN.card_eq]
  have hsum_eq : (∑ s ∈ B, (N ∩ s).card) = 2 * B.card := by
    rw [Finset.sum_congr rfl hterm]
    simp [mul_comm]
  rw [hsum_eq] at hsumle
  simpa [N] using hsumle

/-- A triangle meets the first three parts in two vertices if it contains the apex, and in
three vertices otherwise. -/
private lemma complete_four_partite_t_t_t_1_triangle_packing_le_triangle_intersects_first_three (t : ℕ)
    (s : Finset ((i : Fin 4) × Fin (![t, t, t, 1] i)))
    (hs : (SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))).IsNClique 3 s) :
    let V := (i : Fin 4) × Fin (![t, t, t, 1] i)
    let v : V := ⟨(3 : Fin 4), (⟨0, by simp⟩ : Fin (![t, t, t, 1] 3))⟩
    let S : Finset V := Finset.univ.filter (fun x : V => x.1 ≠ 3)
    3 ≤ (S ∩ s).card + (if v ∈ s then 1 else 0) := by
  intro V v S
  by_cases hvs : v ∈ s
  · have herase_subset : s.erase v ⊆ S ∩ s := by
      intro x hx
      rw [Finset.mem_erase] at hx
      rcases hx with ⟨hxv, hxs⟩
      rw [Finset.mem_inter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hxs⟩
      intro hx3
      have hxv' : x = v := complete_four_partite_t_t_t_1_triangle_packing_le_apex_unique t x hx3
      exact hxv hxv'
    have hcard_erase : (s.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvs, hs.card_eq]
    have : 2 ≤ (S ∩ s).card := by
      rw [← hcard_erase]
      exact Finset.card_le_card herase_subset
    simp [hvs]
    omega
  · have hs_subset : s ⊆ S ∩ s := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, hx⟩
      intro hx3
      have hxv : x = v := complete_four_partite_t_t_t_1_triangle_packing_le_apex_unique t x hx3
      exact hvs (hxv ▸ hx)
    have : 3 ≤ (S ∩ s).card := by
      calc 3 = s.card := hs.card_eq.symm
        _ ≤ (S ∩ s).card := Finset.card_le_card hs_subset
    simp [hvs]
    exact this

/-- The triangle packing number of the complete 4-partite graph K_{t,t,t,1} is at most t^2 + floor(t/2). -/
theorem complete_four_partite_t_t_t_1_triangle_packing_le (t : ℕ) :
    simple_graph_triangle_packing_number
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))) ≤ t ^ 2 + t / 2 := by
  let V := (i : Fin 4) × Fin (![t, t, t, 1] i)
  let G : SimpleGraph V := SimpleGraph.completeMultipartiteGraph (fun i : Fin 4 => Fin (![t, t, t, 1] i))
  let v : V := ⟨(3 : Fin 4), (⟨0, by simp⟩ : Fin (![t, t, t, 1] 3))⟩
  let S : Finset V := Finset.univ.filter (fun x : V => x.1 ≠ 3)
  unfold simple_graph_triangle_packing_number
  apply csSup_le
  · exact ⟨0, ∅, by simp, by simp, rfl⟩
  · rintro n ⟨T, htri, hpw, rfl⟩
    have hScard : S.card = 3 * t := by
      simpa [S, V] using complete_four_partite_t_t_t_1_triangle_packing_le_first_three_card t
    have hx_bound : ∀ x ∈ S, (T.filter (fun s => x ∈ s)).card ≤ t := by
      intro x hx
      have hxne : x.1 ≠ 3 := by
        simpa [S] using hx
      have h2 := complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_count_two_le_card G T htri hpw x
      have hN := complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_lt3 t x hxne
      change (G.neighborFinset x).card = 2 * t + 1 at hN
      rw [hN] at h2
      have hstrict : 2 * (T.filter (fun s => x ∈ s)).card < 2 * (t + 1) := by
        calc 2 * (T.filter (fun s => x ∈ s)).card ≤ 2 * t + 1 := h2
          _ < 2 * t + 2 := by omega
          _ = 2 * (t + 1) := by ring
      exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by norm_num : 0 < 2)).mp hstrict)
    have hsumle := Finset.sum_card_inter_le (s := S) (B := T) (n := t) hx_bound
    have hsumle' : (∑ s ∈ T, (S ∩ s).card) ≤ 3 * t * t := by
      calc (∑ s ∈ T, (S ∩ s).card) ≤ S.card * t := hsumle
        _ = 3 * t * t := by rw [hScard]
    let q : ℕ := (T.filter (fun s => v ∈ s)).card
    have hpoint : ∀ s ∈ T, 3 ≤ (S ∩ s).card + (if v ∈ s then 1 else 0) := by
      intro s hs
      exact complete_four_partite_t_t_t_1_triangle_packing_le_triangle_intersects_first_three t s (htri s hs)
    have h3T : 3 * T.card ≤ (∑ s ∈ T, (S ∩ s).card) + q := by
      calc 3 * T.card = ∑ s ∈ T, 3 := by simp [mul_comm]
        _ ≤ ∑ s ∈ T, ((S ∩ s).card + (if v ∈ s then 1 else 0)) := Finset.sum_le_sum hpoint
        _ = (∑ s ∈ T, (S ∩ s).card) + ∑ s ∈ T, (if v ∈ s then 1 else 0) := Finset.sum_add_distrib
        _ = (∑ s ∈ T, (S ∩ s).card) + q := by
          congr 1
          rw [← Finset.card_filter]
    have h3T' : 3 * T.card ≤ 3 * t * t + q := le_trans h3T (Nat.add_le_add_right hsumle' q)
    have hq2 : 2 * q ≤ 3 * t := by
      have hgen := complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_count_two_le_card G T htri hpw v
      have hvN := complete_four_partite_t_t_t_1_triangle_packing_le_neighbor_card_eq3 t v (by rfl)
      change (G.neighborFinset v).card = 3 * t at hvN
      rw [hvN] at hgen
      simpa [q] using hgen
    have h6 : 6 * T.card ≤ 6 * t ^ 2 + 3 * t := by
      nlinarith
    omega
