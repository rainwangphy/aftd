import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercube
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercubeOneSecondPlayerWin
import AFTD.Kb.GameTheoryEconomics.Mex
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.LinkstonesMove

/-!
# linkstones_hypercube_three_second_player_win

Topic: combinatorial_games   Node: f29fbdf75024

Provenance: formalization of a published result. Source: arXiv:2612.31793 Theorem 11 (d=3) -- A New Combinatorial Game, LinkStones: Definition and Properties

In LinkStones played on the 3-dimensional hypercube graph Q_3 (linkstones_hypercube 3), the initial empty state ∅ : Finset (Fin 3 → Bool) has Sprague-Grundy value 0: impartial_game_grundy (linkstones_hypercube 3) ∅ = 0.
-/

instance linkstones_hypercube_three_second_player_win_instDecidableAdj (n : ℕ) :
    DecidableRel (hypercube_graph n).Adj :=
  fun u v => inferInstanceAs (Decidable (hammingDist u v = 1))

instance linkstones_hypercube_three_second_player_win_instDecidableMove
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S S' : Finset V) : Decidable (linkstones_move G S S') := by
  unfold linkstones_move
  infer_instance

instance linkstones_hypercube_three_second_player_win_instDecidableMoves
    (d : ℕ) (S S' : Finset (Fin d → Bool)) :
    Decidable ((linkstones_hypercube d).moves S S') :=
  linkstones_hypercube_three_second_player_win_instDecidableMove (hypercube_graph d) S S'

instance linkstones_hypercube_three_second_player_win_instFintypeFinset :
    Fintype (Finset (Fin 3 → Bool)) :=
  Finset.fintype

def linkstones_hypercube_three_second_player_win_closed_neighbor (v : Fin 3 → Bool) : Finset (Fin 3 → Bool) :=
  insert v (Finset.filter (fun u => (hypercube_graph 3).Adj v u) Finset.univ)

theorem linkstones_hypercube_three_second_player_win_move_closed (v : Fin 3 → Bool) :
    (linkstones_hypercube 3).moves {v} (linkstones_hypercube_three_second_player_win_closed_neighbor v) := by
  revert v
  decide

theorem linkstones_hypercube_three_second_player_win_move_univ (v : Fin 3 → Bool) (S' : Finset (Fin 3 → Bool))
    (hS' : (linkstones_hypercube 3).moves (linkstones_hypercube_three_second_player_win_closed_neighbor v) S') :
    (linkstones_hypercube 3).moves S' Finset.univ := by
  revert v S'
  decide

/-- In LinkStones on Q_3, the second player wins (Sprague-Grundy value 0). -/
theorem linkstones_hypercube_three_second_player_win :
    impartial_game_grundy (linkstones_hypercube 3) ∅ = 0 := by
  apply linkstones_hypercube_one_second_player_win_grundy_empty_eq_zero_of_singletons
  intro v
  have huniv_zero : impartial_game_grundy (linkstones_hypercube 3) Finset.univ = 0 :=
    linkstones_hypercube_one_second_player_win_impartial_game_grundy_univ_eq_zero (hypercube_graph 3)
  have h_ne : ∀ S' : Finset (Fin 3 → Bool),
      (linkstones_hypercube 3).moves (linkstones_hypercube_three_second_player_win_closed_neighbor v) S' →
      impartial_game_grundy (linkstones_hypercube 3) S' ≠ 0 := by
    intro S' hS'
    exact linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
      (linkstones_hypercube 3) S' Finset.univ
      (linkstones_hypercube_three_second_player_win_move_univ v S' hS') huniv_zero
  have h_closed_zero : impartial_game_grundy (linkstones_hypercube 3) (linkstones_hypercube_three_second_player_win_closed_neighbor v) = 0 := by
    rw [linkstones_hypercube_one_second_player_win_impartial_game_grundy_eq]
    apply linkstones_hypercube_one_second_player_win_mex_eq_zero_of_not_mem
    rintro ⟨⟨S', hS'⟩, h0⟩
    exact h_ne S' hS' h0
  exact linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
    (linkstones_hypercube 3) {v} (linkstones_hypercube_three_second_player_win_closed_neighbor v)
    (linkstones_hypercube_three_second_player_win_move_closed v) h_closed_zero
