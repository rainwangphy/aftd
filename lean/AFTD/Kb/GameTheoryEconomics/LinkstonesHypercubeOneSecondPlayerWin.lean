import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercube
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameTerminalValues
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.LinkstonesGame
import AFTD.Kb.GameTheoryEconomics.LinkstonesMove
import AFTD.Kb.GameTheoryEconomics.Mex

/-!
# linkstones_hypercube_one_second_player_win

Topic: combinatorial_games   Node: 7b5e12013aaf

Provenance: formalization of a published result. Source: arXiv:2612.31793 Theorem 11 (d=1) -- A New Combinatorial Game, LinkStones: Definition and Properties

In LinkStones played on the 1-dimensional hypercube graph Q_1 (linkstones_hypercube 1), the initial empty state ∅ : Finset (Fin 1 → Bool) has Sprague-Grundy value 0: impartial_game_grundy (linkstones_hypercube 1) ∅ = 0.
-/

theorem linkstones_hypercube_one_second_player_win_impartial_game_grundy_eq
    {α : Type*} (G : ImpartialGame α) (x : α) :
    impartial_game_grundy G x = mex (Set.range (fun (m : {y // G.moves x y}) => impartial_game_grundy G m.1)) := by
  unfold impartial_game_grundy
  rw [WellFounded.fix_eq]

theorem linkstones_hypercube_one_second_player_win_mex_eq_zero_of_not_mem
    {s : Set ℕ} (h : 0 ∉ s) : mex s = 0 := by
  unfold mex
  exact Nat.sInf_eq_zero.mpr (Or.inl h)

theorem linkstones_hypercube_one_second_player_win_linkstones_moves_empty
    {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (linkstones_game G).moves ∅ S ↔ ∃ v : V, S = {v} := by
  change linkstones_move G ∅ S ↔ ∃ v : V, S = {v}
  unfold linkstones_move
  simp

theorem linkstones_hypercube_one_second_player_win_grundy_empty_eq_zero_of_singletons
    {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (h : ∀ v : V, impartial_game_grundy (linkstones_game G) {v} ≠ 0) :
    impartial_game_grundy (linkstones_game G) ∅ = 0 := by
  rw [linkstones_hypercube_one_second_player_win_impartial_game_grundy_eq]
  apply linkstones_hypercube_one_second_player_win_mex_eq_zero_of_not_mem
  rintro ⟨⟨S, hS⟩, (h0 : impartial_game_grundy (linkstones_game G) S = 0)⟩
  rw [linkstones_hypercube_one_second_player_win_linkstones_moves_empty] at hS
  rcases hS with ⟨v, rfl⟩
  exact h v h0

theorem linkstones_hypercube_one_second_player_win_linkstones_no_moves_univ
    {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) (S' : Finset V) :
    ¬ (linkstones_game G).moves Finset.univ S' := by
  change ¬ linkstones_move G Finset.univ S'
  unfold linkstones_move
  rintro (⟨h, -⟩ | ⟨-, hsub, -⟩)
  · exact Finset.univ_nonempty.ne_empty h
  · exact lt_irrefl _ (hsub.trans_le (Finset.subset_univ S'))

theorem linkstones_hypercube_one_second_player_win_impartial_game_grundy_univ_eq_zero
    {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    impartial_game_grundy (linkstones_game G) Finset.univ = 0 := by
  have h := linkstones_hypercube_one_second_player_win_linkstones_no_moves_univ G
  exact (impartial_game_terminal_values (linkstones_game G) Finset.univ h).1

theorem linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
    {α : Type*} [Finite α] (G : ImpartialGame α) (x : α)
    (y : α) (hxy : G.moves x y) (hy0 : impartial_game_grundy G y = 0) :
    impartial_game_grundy G x ≠ 0 := by
  rw [linkstones_hypercube_one_second_player_win_impartial_game_grundy_eq]
  intro hmex
  unfold mex at hmex
  have hne : (Set.range (fun (m : {y // G.moves x y}) => impartial_game_grundy G m.1))ᶜ.Nonempty := by
    have : (Set.range (fun (m : {y // G.moves x y}) => impartial_game_grundy G m.1)).Finite :=
      Set.finite_range _
    exact this.infinite_compl.nonempty
  have hmem := Nat.sInf_mem hne
  rw [hmex] at hmem
  apply hmem
  exact ⟨⟨y, hxy⟩, hy0⟩

theorem linkstones_hypercube_one_second_player_win_move_univ (v : Fin 1 → Bool) :
    (linkstones_hypercube 1).moves {v} Finset.univ := by
  change linkstones_move (hypercube_graph 1) {v} Finset.univ
  unfold linkstones_move
  right
  refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro h_eq
    have h1 : ({v} : Finset (Fin 1 → Bool)).card = (Finset.univ : Finset (Fin 1 → Bool)).card := by rw [h_eq]
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h1
    norm_num at h1
  · intro u hu
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
    refine ⟨v, Finset.mem_singleton_self v, ?_⟩
    change hammingDist v u = 1
    unfold hammingDist
    have h0 : v 0 ≠ u 0 := by
      intro h_eq
      apply hu.2
      ext i
      fin_cases i
      exact h_eq.symm
    have hset : (Finset.univ.filter fun i : Fin 1 => v i ≠ u i) = {0} := by
      ext i
      fin_cases i
      simp [h0]
    rw [hset]
    exact Finset.card_singleton 0

/-- In LinkStones on Q_1, the second player wins (Sprague-Grundy value 0). -/
theorem linkstones_hypercube_one_second_player_win :
    impartial_game_grundy (linkstones_hypercube 1) ∅ = 0 := by
  apply linkstones_hypercube_one_second_player_win_grundy_empty_eq_zero_of_singletons
  intro v
  apply linkstones_hypercube_one_second_player_win_impartial_game_grundy_ne_zero_of_move_zero
    (linkstones_hypercube 1) {v} Finset.univ
  · exact linkstones_hypercube_one_second_player_win_move_univ v
  · exact linkstones_hypercube_one_second_player_win_impartial_game_grundy_univ_eq_zero (hypercube_graph 1)
