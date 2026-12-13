import AFTD.Prelude
import AFTD.Kb.Tcs.HolyGraphs

/-!
# connectedHolyGraphs

Topic: combinatorics   Node: ea7b6720e00b

Provenance: formalization of a published result. Source: arXiv:2612.12109 Lemma 23

For a natural number n, connectedHolyGraphs n is defined as the finite set (Finset) of simple graphs in holyGraphs n that are connected (SimpleGraph.Connected).
-/

/-- The finset of connected holy graphs on Fin n. -/
noncomputable def connectedHolyGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  open Classical in
  Finset.filter (fun G => G.Connected) (holyGraphs n)
