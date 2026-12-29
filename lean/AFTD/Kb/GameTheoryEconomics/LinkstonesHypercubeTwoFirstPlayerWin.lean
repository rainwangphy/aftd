import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercube
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.Mex
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercubeOneSecondPlayerWin

/-!
# linkstones_hypercube_two_first_player_win

Topic: combinatorial_games   Node: 0b47df4abe7f

Provenance: formalization of a published result. Source: arXiv:2612.31793 Theorem 11 (d=2) -- A New Combinatorial Game, LinkStones: Definition and Properties

In LinkStones played on the 2-dimensional hypercube graph Q_2 (linkstones_hypercube 2), the initial empty state ∅ : Finset (Fin 2 → Bool) has non-zero Sprague-Grundy value: impartial_game_grundy (linkstones_hypercube 2) ∅ ≠ 0.
-/

private instance linkstones_hypercube_two_first_player_win_instDecidableAdj (n : ℕ) :
    DecidableRel (hypercube_graph n).Adj :=
  fun u v => inferInstanceAs (Decidable (hammingDist u v = 1))

private instance linkstones_hypercube_two_first_player_win_instDecidableMove
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S S' : Finset V) : Decidable (linkstones_move G S S') := by
  unfold linkstones_move
  infer_instance

private instance linkstones_hypercube_two_first_player_win_instDecidableMoves
    (d : ℕ) (S S' : Finset (Fin d → Bool)) :
    Decidable ((linkstones_hypercube d).moves S S') :=
  linkstones_hypercube_two_first_player_win_instDecidableMove (hypercube_graph d) S S'

private instance linkstones_hypercube_two_first_player_win_instFintypeFinset :
    Fintype (Finset (Fin 2 → Bool)) :=
  Finset.fintype

private def linkstones_hypercube_two_first_player_win_v0 : Fin 2 → Bool := fun _ => false

/-- In LinkStones on Q_2, the first player wins (Sprague-Grundy value ≠ 0). -/
theorem linkstones_hypercube_two_first_player_win :
    impartial_game_grundy (linkstones_hypercube 2) ∅ ≠ 0 := by
  have hmove_univ : ∀ S' : Finset (Fin 2 → Bool),
      (linkstones_hypercube 2).moves {linkstones_hypercube_two_first_player_win_v0} S' →
      (linkstones_hypercube 2).moves S' Finset.univ := by
    decide
  have huniv_zero : impartial_game_grundy (linkstones_hypercube 2) Finset.univ = 0 :=
    linkstones_hypercube_one_second_player_win_impartial_game_grundy_univ_eq_zero (hypercube_graph 2)
  have h_ne : ∀ S' : Finset (Fin 2 → Bool),
      (linkstones_hypercube 2).moves {linkstones_hypercube_two_first_player_win_v0} S' →
      impartial_game_grundy (linkstones_hypercube 2) S' ≠ 0 := by
    intro S' hS'
    exact linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
      (linkstones_hypercube 2) S' Finset.univ (hmove_univ S' hS') huniv_zero
  have hv0_zero : impartial_game_grundy (linkstones_hypercube 2) {linkstones_hypercube_two_first_player_win_v0} = 0 := by
    rw [linkstones_hypercube_one_second_player_win_impartial_game_grundy_eq]
    apply linkstones_hypercube_one_second_player_win_mex_eq_zero_of_not_mem
    rintro ⟨⟨S', hS'⟩, h0⟩
    exact h_ne S' hS' h0
  have hmove0 : (linkstones_hypercube 2).moves ∅ {linkstones_hypercube_two_first_player_win_v0} := by
    decide
  exact linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
    (linkstones_hypercube 2) ∅ {linkstones_hypercube_two_first_player_win_v0} hmove0 hv0_zero
