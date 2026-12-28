import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsHavocWinningCommittee
import AFTD.Kb.GameTheoryEconomics.HavocCommitteeScoreAdd
import AFTD.Kb.GameTheoryEconomics.HavocCommitteeScore

/-!
# havoc_consistency

Topic: social_choice   Node: 6ec08e39378a

Provenance: helper lemma. arXiv:2612.37812, Proof 4.5, lines 666-679

For a candidate type C with decidable equality and a linear order, two approval profiles A₁ and A₂ represented as multisets of finite subsets of C, a natural number k, and a finite subset W of C, if there exists a size-k committee winning under HAVOC in both A₁ and A₂, then W is winning under the multiset sum A₁ + A₂ if and only if W is winning under both A₁ and A₂.
-/

/-- HAVOC satisfies consistency under multiset sum of approval profiles. -/
theorem havoc_consistency {C : Type*} [DecidableEq C] [LinearOrder C]
    (A₁ A₂ : Multiset (Finset C)) (k : ℕ)
    (h_inter : ∃ W, is_havoc_winning_committee A₁ k W ∧ is_havoc_winning_committee A₂ k W)
    (W : Finset C) :
    is_havoc_winning_committee (A₁ + A₂) k W ↔
      is_havoc_winning_committee A₁ k W ∧ is_havoc_winning_committee A₂ k W := by
  constructor
  · intro h12
    rcases h_inter with ⟨W₀, h0_1, h0_2⟩
    unfold is_havoc_winning_committee at h12 h0_1 h0_2
    rcases h12 with ⟨hWk, h12max⟩
    rcases h0_1 with ⟨hW0k, h1max⟩
    rcases h0_2 with ⟨-, h2max⟩
    have le1 : havoc_committee_score A₁ W ≤ havoc_committee_score A₁ W₀ := h1max W hWk
    have le2 : havoc_committee_score A₂ W ≤ havoc_committee_score A₂ W₀ := h2max W hWk
    have le12 : havoc_committee_score (A₁ + A₂) W₀ ≤ havoc_committee_score (A₁ + A₂) W :=
      h12max W₀ hW0k
    rw [havoc_committee_score_add, havoc_committee_score_add] at le12
    have eq1 : havoc_committee_score A₁ W = havoc_committee_score A₁ W₀ := by linarith
    have eq2 : havoc_committee_score A₂ W = havoc_committee_score A₂ W₀ := by linarith
    refine ⟨⟨hWk, fun W' hW' => ?_⟩, ⟨hWk, fun W' hW' => ?_⟩⟩
    · rw [eq1]
      exact h1max W' hW'
    · rw [eq2]
      exact h2max W' hW'
  · rintro ⟨⟨hWk, h1max⟩, ⟨-, h2max⟩⟩
    refine ⟨hWk, fun W' hW' => ?_⟩
    rw [havoc_committee_score_add, havoc_committee_score_add]
    exact add_le_add (h1max W' hW') (h2max W' hW')
