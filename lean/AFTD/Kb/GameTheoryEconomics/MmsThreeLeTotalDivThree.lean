import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_three_le_total_div_three

Topic: fair_division   Node: 4d1319963a6d

Provenance: helper lemma. arXiv:2612.40088 Section 4

For any finite set of goods M and nonnegative additive valuation v on M, three times the 3-agent maximin share is at most the total valuation of all goods in M.
-/

/-- The 3-agent maximin share is at most one third of the total valuation. -/
lemma mms_three_le_total_div_three {α : Type*} [DecidableEq α]
    (M : Finset α) (v : α → NNReal) :
    3 * (⨆ P : {P : Fin 3 → Finset α // (∀ j, P j ⊆ M) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧ Finset.univ.biUnion P = M},
          ⨅ j : Fin 3, ∑ g ∈ P.val j, v g) ≤
    ∑ g ∈ M, v g := by
  have hpos : (0 : NNReal) < 3 := by norm_num
  rw [← le_div_iff₀' hpos]
  apply ciSup_le'
  intro P
  rw [le_div_iff₀' hpos]
  have h_disj := P.2.2.1
  have h_union := P.2.2.2
  have h_sum : ∑ g ∈ M, v g = ∑ j : Fin 3, ∑ g ∈ P.val j, v g := by
    conv_lhs => rw [← h_union]
    rw [Finset.sum_biUnion]
    intro j₁ _ j₂ _ hj
    exact h_disj j₁ j₂ hj
  rw [h_sum]
  have h1 : ∑ j : Fin 3, (⨅ i : Fin 3, ∑ g ∈ P.val i, v g) ≤ ∑ j : Fin 3, ∑ g ∈ P.val j, v g := by
    apply Finset.sum_le_sum
    intro j _
    exact ciInf_le' (fun i => ∑ g ∈ P.val i, v g) j
  have h2 : ∑ j : Fin 3, (⨅ i : Fin 3, ∑ g ∈ P.val i, v g) = 3 * (⨅ i : Fin 3, ∑ g ∈ P.val i, v g) := by simp
  rwa [h2] at h1
