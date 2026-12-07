import AFTD.Prelude

/-!
# DegreeSevenQuotientVertex

Topic: graphs   Node: 188834a2c4d4

Provenance: formalization of a published result. Source: arXiv:2612.04223 Lemma A.1

The nine-element vertex type DegreeSevenQuotientVertex consisting of seven vertices r i for i in Fin 7 representing the vertices of a seven-vertex graph R, together with two additional vertices v and c.
-/

/-- Nine-element vertex type with 7 base vertices and two distinguished vertices v and c. -/
inductive DegreeSevenQuotientVertex : Type where
  | r (i : Fin 7) : DegreeSevenQuotientVertex
  | v : DegreeSevenQuotientVertex
  | c : DegreeSevenQuotientVertex
deriving DecidableEq, Fintype
