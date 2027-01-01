import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TournamentScoresThreeExactBorda
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable

/-!
# tournament_scores_unit_ballots_spread_two

Topic: social_choice   Node: 5369a1c06a68

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Consequence of exact score realization for small score spread.

If d is the outdegree vector of a tournament on n vertices and every two scores differ by at most two, there are three linear ballots on Fin n in which every ordered pair of distinct candidates has a voter preferring the first and the total number of opponents ranked below each i across voters equals n minus one plus d(i).
-/

theorem tournament_scores_unit_ballots_spread_two (n : ℕ) (d : Fin n → ℕ)
    (h : tournament_degree_vector_realizable n d)
    (near : ∀ i j, d i ≤ d j + 2)
    :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  obtain ⟨P, both, score⟩ := tournament_scores_three_exact_borda n d h
  exact ⟨P, fun i j ne => both i j ne (near j i), score⟩
