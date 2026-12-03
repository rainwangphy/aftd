import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.C

/-!
# perfect_code_deleteEdges_not_mem_endpoints

Topic: graphs   Node: f8820bef33d1

Provenance: helper lemma. arXiv:2611.41121 Theorem 42 -- Maximum Edge Repair Costs of Perfect Codes in Graphs

Let G be a finite simple d-regular graph with d ≥ 2 that admits a perfect code, and let u, v be adjacent vertices of G. Every perfect code of the graph obtained by deleting the edge between u and v contains neither u nor v.
-/

/-- For a finite graph `H` and a perfect code `s`, the vertex set splits into the closed
neighborhoods of the codewords, giving `|V| = ∑ c ∈ s, (deg c + 1)`. -/
lemma perfect_code_deleteEdges_not_mem_endpoints_card_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (s : Finset V)
    (hs : is_perfect_code H (↑s : Set V)) :
    Fintype.card V = ∑ c ∈ s, (H.degree c + 1) := by
  classical
  set f : V → V := fun v => Classical.choose (hs v) with hf
  have hf_mem : ∀ v, f v ∈ s := fun v => (Classical.choose_spec (hs v)).1.1
  have hf_adj : ∀ v, f v = v ∨ H.Adj (f v) v := fun v => (Classical.choose_spec (hs v)).1.2
  have hf_uniq : ∀ v c, c ∈ s → (c = v ∨ H.Adj c v) → c = f v :=
    fun v c hc hcv => (Classical.choose_spec (hs v)).2 c ⟨hc, hcv⟩
  have hfib : ∀ c ∈ s, Finset.univ.filter (fun v => f v = c) = insert c (H.neighborFinset c) := by
    intro c hc
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      have hv := hf_adj v
      rw [h] at hv
      simpa [eq_comm] using hv
    · intro h
      have : c = f v := hf_uniq v c hc (h.elim (fun hvc => Or.inl hvc.symm) Or.inr)
      exact this.symm
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = ∑ c ∈ s, (Finset.univ.filter (fun v => f v = c)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x _ => hf_mem x)
    _ = ∑ c ∈ s, (H.degree c + 1) := by
          refine Finset.sum_congr rfl (fun c hc => ?_)
          rw [hfib c hc, Finset.card_insert_of_notMem (H.notMem_neighborFinset_self c),
            SimpleGraph.card_neighborFinset_eq_degree]

/-- In a finite d-regular graph with d ≥ 2 that admits a perfect code, every perfect code of the graph obtained by deleting an edge contains neither endpoint of that edge. -/
theorem perfect_code_deleteEdges_not_mem_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d) (h_reg : G.IsRegularOfDegree d)
    (h_code : ∃ C : Set V, is_perfect_code G C) (u v : V) (h_edge : G.Adj u v)
    {D : Set V} (hD : is_perfect_code (G.deleteEdges {s(u, v)}) D) :
    u ∉ D ∧ v ∉ D := by
  classical
  obtain ⟨C, hC⟩ := h_code
  have hne : u ≠ v := h_edge.ne
  have hHD : is_perfect_code (G.deleteEdges {s(u, v)}) ((D.toFinset : Finset V) : Set V) := by
    have h : ((D.toFinset : Finset V) : Set V) = D := Set.coe_toFinset D
    rw [h]; exact hD
  have hGC : is_perfect_code G ((C.toFinset : Finset V) : Set V) := by
    have h : ((C.toFinset : Finset V) : Set V) = C := Set.coe_toFinset C
    rw [h]; exact hC
  have keyH := perfect_code_deleteEdges_not_mem_endpoints_card_sum
    (G.deleteEdges {s(u, v)}) D.toFinset hHD
  have keyG := perfect_code_deleteEdges_not_mem_endpoints_card_sum G C.toFinset hGC
  have hnb_u : (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.congr_right]
    tauto
  have hnb_v : (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, true_and, ne_eq]
    grind
  have hdeg_u : (G.deleteEdges {s(u, v)}).degree u = d - 1 := by
    rw [SimpleGraph.degree, hnb_u, Finset.card_erase_of_mem (by simp [h_edge]),
      SimpleGraph.card_neighborFinset_eq_degree, h_reg.degree_eq]
  have hdeg_v : (G.deleteEdges {s(u, v)}).degree v = d - 1 := by
    rw [SimpleGraph.degree, hnb_v, Finset.card_erase_of_mem (by simp [h_edge.symm]),
      SimpleGraph.card_neighborFinset_eq_degree, h_reg.degree_eq]
  have hdeg_other : ∀ c, c ≠ u → c ≠ v → (G.deleteEdges {s(u, v)}).degree c = d := by
    intro c hcu hcv
    have hnb : (G.deleteEdges {s(u, v)}).neighborFinset c = G.neighborFinset c := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, _⟩; exact h
      · intro h
        refine ⟨h, ?_⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hcu h1
        · exact hcv h1
    rw [SimpleGraph.degree, hnb, SimpleGraph.card_neighborFinset_eq_degree, h_reg.degree_eq]
  have hpt : ∀ c, (G.deleteEdges {s(u, v)}).degree c + 1
      = (d + 1) - (if c ∈ ({u, v} : Finset V) then 1 else 0) := by
    intro c
    by_cases hc : c ∈ ({u, v} : Finset V)
    · rw [if_pos hc]
      rcases Finset.mem_insert.mp hc with rfl | hcv
      · rw [hdeg_u]; omega
      · rw [Finset.mem_singleton.mp hcv, hdeg_v]; omega
    · rw [if_neg hc, Nat.sub_zero]
      rw [hdeg_other c (by rintro rfl; exact hc (by simp)) (by rintro rfl; exact hc (by simp))]
  have hsplit : (∑ c ∈ D.toFinset, ((d + 1) - (if c ∈ ({u, v} : Finset V) then 1 else 0)))
      = (∑ c ∈ D.toFinset, (d + 1))
        - ∑ c ∈ D.toFinset, (if c ∈ ({u, v} : Finset V) then 1 else 0) := by
    refine Finset.sum_tsub_distrib (s := D.toFinset) (f := fun _ => d + 1)
      (g := fun c => if c ∈ ({u, v} : Finset V) then 1 else 0) (fun x _ => ?_)
    split <;> simp
  have hconst : (∑ c ∈ D.toFinset, (d + 1)) = D.toFinset.card * (d + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hsumA : (∑ c ∈ D.toFinset, (if c ∈ ({u, v} : Finset V) then 1 else 0))
      = (D.toFinset ∩ ({u, v} : Finset V)).card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]
  have hVH' : Fintype.card V
      = D.toFinset.card * (d + 1) - (D.toFinset ∩ ({u, v} : Finset V)).card := by
    rw [keyH, Finset.sum_congr rfl (fun c _ => hpt c), hsplit, hconst, hsumA]
  have hle : (D.toFinset ∩ ({u, v} : Finset V)).card ≤ D.toFinset.card * (d + 1) := by
    calc (D.toFinset ∩ ({u, v} : Finset V)).card ≤ D.toFinset.card :=
          Finset.card_le_card Finset.inter_subset_left
      _ ≤ D.toFinset.card * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hVH : Fintype.card V + (D.toFinset ∩ ({u, v} : Finset V)).card
      = (d + 1) * D.toFinset.card := by
    have he := Nat.add_sub_cancel' hle
    rw [← hVH'] at he
    rw [Nat.add_comm, he, Nat.mul_comm]
  have hG : (d + 1) * C.toFinset.card = Fintype.card V := by
    have h1 : (∑ c ∈ C.toFinset, (G.degree c + 1)) = (∑ c ∈ C.toFinset, (d + 1)) :=
      Finset.sum_congr rfl (fun c _ => by rw [h_reg.degree_eq c])
    rw [keyG, h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have hsum : (d + 1) * C.toFinset.card + (D.toFinset ∩ ({u, v} : Finset V)).card
      = (d + 1) * D.toFinset.card := by
    rw [hG]; exact hVH
  have hle' : (d + 1) * C.toFinset.card ≤ (d + 1) * D.toFinset.card := by
    rw [← hsum]; exact Nat.le_add_right _ _
  have hCle : C.toFinset.card ≤ D.toFinset.card :=
    Nat.le_of_mul_le_mul_left hle' (by omega)
  have he0 : (D.toFinset ∩ ({u, v} : Finset V)).card = 0 := by
    have hdvd : (d + 1) ∣ (D.toFinset ∩ ({u, v} : Finset V)).card := by
      refine ⟨D.toFinset.card - C.toFinset.card, ?_⟩
      rw [Nat.mul_sub, ← hsum, Nat.add_sub_cancel_left]
    have hlt : (D.toFinset ∩ ({u, v} : Finset V)).card < d + 1 := by
      have h2 : (D.toFinset ∩ ({u, v} : Finset V)).card ≤ ({u, v} : Finset V).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : ({u, v} : Finset V).card = 2 := by simp [hne]
      omega
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have hdisj : D.toFinset ∩ ({u, v} : Finset V) = ∅ := Finset.card_eq_zero.mp he0
  constructor
  · intro hu
    have hmem : u ∈ D.toFinset ∩ ({u, v} : Finset V) := by
      rw [Finset.mem_inter]
      exact ⟨by simpa using hu, by simp⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty u hmem
  · intro hv
    have hmem : v ∈ D.toFinset ∩ ({u, v} : Finset V) := by
      rw [Finset.mem_inter]
      exact ⟨by simpa using hv, by simp⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty v hmem
