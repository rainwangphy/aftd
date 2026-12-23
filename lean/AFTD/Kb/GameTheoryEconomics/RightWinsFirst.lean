import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.GameStep

/-!
# RightWinsFirst

Topic: combinatorial_games   Node: 4326fa93fa20

Provenance: formalization of a published result. Source: arXiv:2612.33204 Section 2.2

An inductive predicate asserting that Right has a winning strategy moving first from position M : Multiset ℕ+ in a two-digit partizan game G: Right can make a move from M to some M' via game_step with Right's digits such that for every move Left can make from M' via game_step with Left's digits to M'', RightWinsFirst G M'' holds.
-/

/-- Inductive predicate asserting that Right has a winning strategy moving first from position M in normal play. -/
inductive RightWinsFirst (G : TwoDigitPartizanGame) : Multiset ℕ+ → Prop | step (M : Multiset ℕ+) (M' : Multiset ℕ+) :
      game_step G.right_d0 G.right_d1 G.right_d2 M M' →
      (∀ M'', game_step G.left_d0 G.left_d1 G.left_d2 M' M'' → RightWinsFirst G M'') →
      RightWinsFirst G M
