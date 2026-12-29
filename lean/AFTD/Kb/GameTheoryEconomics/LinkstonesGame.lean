import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesMove
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# linkstones_game

Topic: combinatorial_games   Node: 8fd8e9f32c3e

Provenance: formalization of a published result. Source: arXiv:2612.31793 Sec. 5 -- A New Combinatorial Game, LinkStones: Definition and Properties

For any finite type V with decidable equality and simple graph G on V, linkstones_game G is the acyclic impartial game ImpartialGame (Finset V) with moves linkstones_move G and well-foundedness proven by the decreasing measure Fintype.card V - S.card.
-/

/-- The acyclic impartial game of LinkStones on a finite graph G with normal play convention. -/
noncomputable def linkstones_game {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) :
    ImpartialGame (Finset V) where
  moves := linkstones_move G
  wf := Subrelation.wf (fun {S' S} (h : linkstones_move G S S') => by
    have hlt : S.card < S'.card := by
      rcases h with ⟨hS, v, rfl⟩ | ⟨_, hsub, _⟩
      · rw [hS, Finset.card_empty, Finset.card_singleton]; exact Nat.zero_lt_one
      · exact Finset.card_lt_card hsub
    have hle : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hle) hlt)
    (measure (fun S => Fintype.card V - S.card)).wf
