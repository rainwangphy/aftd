import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLe
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostExistsOfNeTop
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.Order

/-!
# perfect_code_edge_repair_cost_le_card_sub_one

Topic: graphs   Node: 0c834b0b5c27

Provenance: helper lemma. Step of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Proposition 9 (the bound r(Γ,C;e) ≤ n−1 for finite costs).

Let V be a finite type with at least two elements (2 ≤ Nat.card V), G a graph on V, C a perfect code of G and e an edge of G. If the single-edge repair cost r(G, C; e) is not ⊤, then it is at most Nat.card V − 1.
-/

lemma in1453_encard_le {V : Type*} [Finite V] (S : Set V) (x : V) (hx : x ∉ S) :
    S.encard ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  have hfin : S.Finite := Set.toFinite S
  rw [← hfin.cast_ncard_eq]
  have h1 : S.ncard < (Set.univ : Set V).ncard :=
    Set.ncard_lt_ncard ⟨Set.subset_univ S, fun h => hx (h (Set.mem_univ x))⟩ (Set.toFinite _)
  rw [Set.ncard_univ] at h1
  exact_mod_cast (by omega : S.ncard ≤ Nat.card V - 1)

lemma in1453_adj {V : Type*} (G : SimpleGraph V) (u v c x : V) (hcu : c ≠ u) (hcv : c ≠ v) :
    (G.deleteEdges {s(u, v)}).Adj c x ↔ G.Adj c x := by
  rw [SimpleGraph.deleteEdges_adj]
  simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff]
  tauto

theorem perfect_code_edge_repair_cost_le_card_sub_one {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V)
    (G : SimpleGraph V) (C : Set V) (hC : is_perfect_code G C) (e : Sym2 V) (he : e ∈ G.edgeSet)
    (h : perfect_code_edge_repair_cost G C e ≠ ⊤) :
    perfect_code_edge_repair_cost G C e ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨D, hD, hDeq⟩ := perfect_code_edge_repair_cost_exists_of_ne_top G C e h
  induction e using Sym2.ind with
  | _ u v =>
  have huv : G.Adj u v := he
  -- symmetric core: u ∈ C
  have core : ∀ (u v : V), G.Adj u v → is_perfect_code (G.deleteEdges {s(u, v)}) D →
      perfect_code_edge_repair_cost G C s(u, v) = (symmDiff C D).encard → u ∈ C →
      perfect_code_edge_repair_cost G C s(u, v) ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
    intro u v huv hD hDeq hu
    have hne : u ≠ v := huv.ne
    have hvC : v ∉ C := by
      intro hv
      obtain ⟨c, -, hc⟩ := hC v
      have h1 := hc u ⟨hu, Or.inr huv⟩
      have h2 := hc v ⟨hv, Or.inl rfl⟩
      exact hne (h1.trans h2.symm)
    have hnuv : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]; simp
    by_cases hiso : ∃ w, (G.deleteEdges {s(u, v)}).Adj w v
    · -- some vertex is not in the symmetric difference
      obtain ⟨w, hw⟩ := hiso
      have hwG : G.Adj w v := (SimpleGraph.deleteEdges_adj.mp hw).1
      have hwC : w ∉ C := by
        intro hwC
        obtain ⟨c, -, hc⟩ := hC v
        have h1 := hc u ⟨hu, Or.inr huv⟩
        have h2 := hc w ⟨hwC, Or.inr hwG⟩
        have : u = w := h1.trans h2.symm
        subst this
        exact hnuv hw
      by_cases hvD : v ∈ D
      · by_cases hwD : w ∈ D
        · exfalso
          obtain ⟨c, -, hc⟩ := hD v
          have h1 := hc v ⟨hvD, Or.inl rfl⟩
          have h2 := hc w ⟨hwD, Or.inr hw⟩
          exact hw.ne (h2.trans h1.symm)
        · rw [hDeq]
          exact in1453_encard_le _ w (by simp [Set.mem_symmDiff, hwC, hwD])
      · rw [hDeq]
        exact in1453_encard_le _ v (by simp [Set.mem_symmDiff, hvC, hvD])
    · -- v is isolated after the deletion: C ∪ {v} is a repair of cost 1
      have hiso' : ∀ w, ¬ (G.deleteEdges {s(u, v)}).Adj w v := fun w hw => hiso ⟨w, hw⟩
      have hD' : is_perfect_code (G.deleteEdges {s(u, v)}) (insert v C) := by
        intro x
        by_cases hxv : x = v
        · subst hxv
          refine ⟨x, ⟨Set.mem_insert _ _, Or.inl rfl⟩, ?_⟩
          rintro c ⟨-, hc | hc⟩
          · exact hc
          · exact (hiso' c hc).elim
        · obtain ⟨c, ⟨hcC, hcx⟩, hc⟩ := hC x
          have hcv : c ≠ v := fun h => hvC (h ▸ hcC)
          have hcx' : c = x ∨ (G.deleteEdges {s(u, v)}).Adj c x := by
            rcases hcx with hcx | hcx
            · exact Or.inl hcx
            · refine Or.inr ?_
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hcx, ?_⟩
              simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff]
              rintro (⟨-, h2⟩ | ⟨h1, -⟩)
              · exact hxv h2
              · exact hcv h1
          refine ⟨c, ⟨Set.mem_insert_of_mem _ hcC, hcx'⟩, ?_⟩
          rintro c' ⟨hc'mem, hc'x⟩
          rcases hc'mem with hc'v | hc'C
          · subst hc'v
            rcases hc'x with h | h
            · exact (hxv h.symm).elim
            · exact (hiso' x h.symm).elim
          · refine hc c' ⟨hc'C, ?_⟩
            rcases hc'x with h | h
            · exact Or.inl h
            · exact Or.inr (SimpleGraph.deleteEdges_adj.mp h).1
      refine (perfect_code_edge_repair_cost_le G C _ _ hD').trans ?_
      refine in1453_encard_le _ u ?_
      simp [Set.mem_symmDiff, hu, hne]
  by_cases hu : u ∈ C
  · exact core u v huv hD hDeq hu
  · by_cases hv : v ∈ C
    · have hD2 : is_perfect_code (G.deleteEdges {s(v, u)}) D := by rw [Sym2.eq_swap]; exact hD
      have := core v u huv.symm hD2 (by rw [Sym2.eq_swap]; exact hDeq) hv
      rwa [Sym2.eq_swap] at this
    · -- C itself survives
      have hC' : is_perfect_code (G.deleteEdges {s(u, v)}) C := by
        intro x
        obtain ⟨c, ⟨hcC, hcx⟩, hc⟩ := hC x
        have hcu : c ≠ u := fun h => hu (h ▸ hcC)
        have hcv : c ≠ v := fun h => hv (h ▸ hcC)
        refine ⟨c, ⟨hcC, hcx.imp id (in1453_adj G u v c x hcu hcv).mpr⟩, ?_⟩
        rintro c' ⟨hc'C, hc'x⟩
        refine hc c' ⟨hc'C, hc'x.imp id fun h => (SimpleGraph.deleteEdges_adj.mp h).1⟩
      refine (perfect_code_edge_repair_cost_le G C _ _ hC').trans ?_
      simp
