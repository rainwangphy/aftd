import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.GameStep

/-!
# LeftWinsFirst

Topic: combinatorial_games   Node: 2f7359554841

Provenance: formalization of a published result. Source: arXiv:2612.33204 Section 2.2

An inductive predicate asserting that Left has a winning strategy moving first from position M : Multiset ℕ+ in a two-digit partizan game G: Left can make a move from M to some M' via game_step with Left's digits such that for every move Right can make from M' via game_step with Right's digits to M'', LeftWinsFirst G M'' holds.
-/

/-- Inductive predicate asserting that Left has a winning strategy moving first from position M in normal play. -/
inductive LeftWinsFirst (G : TwoDigitPartizanGame) : Multiset ℕ+ → Prop | step (M : Multiset ℕ+) (M' : Multiset ℕ+) :
      game_step G.left_d0 G.left_d1 G.left_d2 M M' →
      (∀ M'', game_step G.right_d0 G.right_d1 G.right_d2 M' M'' → LeftWinsFirst G M'') →
      LeftWinsFirst G M
