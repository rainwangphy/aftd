import AFTD.Prelude
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph
import AFTD.Kb.Tcs.IsRHuedColoring
import AFTD.Kb.Tcs.ExistsWitnessSetsOverlapBound

/-!
# r_hued_witness_systems_overlap_bound

Topic: graphs   Node: 8e2062647ec0

Provenance: formalization of a published result. Source: arXiv:2612.46373 Lemma 2.4 -- r-Hued Coloring Reconfiguration Graphs for Sparse Graph Classes

Let G be a finite simple graph, let r ≥ 2 and k ≥ 1 be integers, and let α, β be two (k,r)-colorings of G with colors in Fin k. There exist witness systems A, B : V → Finset V of G with parameter r such that α assigns distinct colors to any two adjacent vertices in the witness auxiliary graph Q_A and β assigns distinct colors to any two adjacent vertices in Q_B, such that |A v ∪ B v| ≤ 2 * r - 2 for every vertex v of G, and if r = 2 then A = B.
-/

/-- Witness system overlap bound and common witness systems for (k,r)-colorings (arXiv:2612.46373 Lemma 2.4). -/
theorem r_hued_witness_systems_overlap_bound
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k)
    (α β : G.Coloring (Fin k))
    (hα : is_r_hued_coloring G r α) (hβ : is_r_hued_coloring G r β) :
    ∃ (A B : V → Finset V) (hA : is_witness_system G r A) (hB : is_witness_system G r B),
      (∀ {u v : V}, (witness_auxiliary_graph G A).Adj u v → α u ≠ α v) ∧
      (∀ {u v : V}, (witness_auxiliary_graph G B).Adj u v → β u ≠ β v) ∧
      (∀ v : V, (A v ∪ B v).card ≤ 2 * r - 2) ∧
      (r = 2 → A = B) := by
  have h_local : ∀ v : V, ∃ A B : Finset V,
      A ⊆ G.neighborFinset v ∧ B ⊆ G.neighborFinset v ∧
      A.card = min (G.degree v) r ∧ B.card = min (G.degree v) r ∧
      (∀ u ∈ A, ∀ w ∈ A, α u = α w → u = w) ∧
      (∀ u ∈ B, ∀ w ∈ B, β u = β w → u = w) ∧
      (A ∪ B).card ≤ 2 * r - 2 ∧
      (r = 2 → A = B) := by
    intro v
    have h1 : min (G.neighborFinset v).card r ≤ ((G.neighborFinset v).image α).card := by
      rw [G.card_neighborFinset_eq_degree v]
      exact hα v
    have h2 : min (G.neighborFinset v).card r ≤ ((G.neighborFinset v).image β).card := by
      rw [G.card_neighborFinset_eq_degree v]
      exact hβ v
    obtain ⟨A, B, hAsub, hBsub, hAcard, hBcard, hAinj, hBinj, hunion, heq⟩ :=
      exists_witness_sets_overlap_bound (G.neighborFinset v) α β r hr h1 h2
    rw [G.card_neighborFinset_eq_degree v] at hAcard hBcard
    exact ⟨A, B, hAsub, hBsub, hAcard, hBcard, hAinj, hBinj, hunion, heq⟩
  choose A B hAsub hBsub hAcard hBcard hAinj hBinj hunion heq using h_local
  refine ⟨A, B, ⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩, ?_, ?_, hunion, ?_⟩
  · intro u v huv
    obtain ⟨hne, hadj | ⟨w, hu, hv⟩⟩ := huv
    · exact α.valid hadj
    · intro hcol
      exact hne (hAinj w u hu v hv hcol)
  · intro u v huv
    obtain ⟨hne, hadj | ⟨w, hu, hv⟩⟩ := huv
    · exact β.valid hadj
    · intro hcol
      exact hne (hBinj w u hu v hv hcol)
  · intro hr2
    funext v
    exact heq v hr2
