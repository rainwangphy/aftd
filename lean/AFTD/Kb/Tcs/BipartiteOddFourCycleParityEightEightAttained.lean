import AFTD.Prelude
import AFTD.Kb.Tcs.IsBipartiteOddFourCycleParityTable

/-!
# bipartite_odd_four_cycle_parity_eight_eight_attained

Topic: graphs   Node: 3223fa9a42f5

Provenance: original. Related work: arXiv:2611.21516

For complete bipartite graphs of size 8 by 8, there exists a valid bipartite odd four-cycle parity table of cardinality exactly 112.
-/

abbrev bipartite_odd_four_cycle_parity_eight_eight_attained_F2_3 := Fin 3 → ZMod 2

def bipartite_odd_four_cycle_parity_eight_eight_attained_toF2 (x : Fin 8) :
    bipartite_odd_four_cycle_parity_eight_eight_attained_F2_3 :=
  fun i => (((x.val >>> i.val) &&& 1 : ℕ) : ZMod 2)

def bipartite_odd_four_cycle_parity_eight_eight_attained_pairs8 : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powersetCard 2

def bipartite_odd_four_cycle_parity_eight_eight_attained_F :
    Finset (Finset (Fin 8) × Finset (Fin 8)) :=
  Finset.filter
    (fun (p, q) =>
      p.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2 =
      q.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2)
    (bipartite_odd_four_cycle_parity_eight_eight_attained_pairs8 ×ˢ
     bipartite_odd_four_cycle_parity_eight_eight_attained_pairs8)

lemma bipartite_odd_four_cycle_parity_eight_eight_attained_inter_eq (S T : Finset (Fin 8)) :
    bipartite_odd_four_cycle_parity_eight_eight_attained_F ∩
      (S.powersetCard 2 ×ˢ T.powersetCard 2) =
    (S.powersetCard 2 ×ˢ T.powersetCard 2).filter
      (fun (p, q) =>
        p.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2 =
        q.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2) := by
  ext ⟨p, q⟩
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
    bipartite_odd_four_cycle_parity_eight_eight_attained_F,
    bipartite_odd_four_cycle_parity_eight_eight_attained_pairs8,
    Finset.mem_powersetCard]
  constructor
  · intro h
    exact ⟨⟨h.2.1, h.2.2⟩, h.1.2⟩
  · intro h
    exact ⟨⟨⟨⟨Finset.subset_univ p, h.1.1.2⟩, ⟨Finset.subset_univ q, h.1.2.2⟩⟩, h.2⟩, h.1⟩

lemma bipartite_odd_four_cycle_parity_eight_eight_attained_parity_decide :
    ∀ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 3,
    ∀ T ∈ (Finset.univ : Finset (Fin 8)).powersetCard 3,
      Odd ((S.powersetCard 2 ×ˢ T.powersetCard 2).filter
        (fun (p, q) =>
          p.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2 =
          q.sum bipartite_odd_four_cycle_parity_eight_eight_attained_toF2)).card := by
  decide

lemma bipartite_odd_four_cycle_parity_eight_eight_attained_card :
    bipartite_odd_four_cycle_parity_eight_eight_attained_F.card = 112 := by
  decide

/-- Attainment of the bound 112 for 8-by-8 complete bipartite graphs. -/
theorem bipartite_odd_four_cycle_parity_eight_eight_attained :
    ∃ F, IsBipartiteOddFourCycleParityTable 8 8 F ∧ F.card = 112 := by
  refine ⟨bipartite_odd_four_cycle_parity_eight_eight_attained_F, ⟨?_, ?_⟩,
    bipartite_odd_four_cycle_parity_eight_eight_attained_card⟩
  · intro x hx
    exact Finset.mem_of_mem_filter x hx
  · intro S hS T hT
    rw [bipartite_odd_four_cycle_parity_eight_eight_attained_inter_eq]
    exact bipartite_odd_four_cycle_parity_eight_eight_attained_parity_decide S hS T hT
