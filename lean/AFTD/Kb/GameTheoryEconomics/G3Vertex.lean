import AFTD.Prelude

/-!
# G3Vertex

Topic: combinatorial_games   Node: 223ed8938c75

Provenance: formalization of a published result. Source: arXiv:2611.38855 Example 3.1

The seventeen vertices of the acyclic arena G3: initial vertex s, intermediate Eve vertices a1 through a5, x, y, z, b1 through b5, sink bot, and Adam choice vertices c1 and c2.
-/

/-- The 17 vertices of the acyclic arena G3. -/
inductive G3Vertex where
  | s | a1 | a2 | a3 | a4 | x | a5 | c1 | y | b4 | z | b5 | c2 | b3 | b2 | b1 | bot
  deriving DecidableEq, Repr
