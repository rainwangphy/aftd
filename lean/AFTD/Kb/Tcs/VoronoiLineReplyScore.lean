import AFTD.Prelude

/-!
# voronoi_line_reply_score

Topic: combinatorics   Node: 145a5c035761

Provenance: formalization of a published result. Source: Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Section 2, w(V,P,Q).

For a multiset V of real voters and finite sets P and Q of real sites, voronoi_line_reply_score V P Q is the natural number of votes x in V, counted with multiplicity, such that some q in Q satisfies |x−q| < |x−p| for every p in P. Ties go to P.
-/

/-- For a multiset V of real voters and finite sets P and Q of real sites, voronoi_line_reply_score V P Q is the natural number of votes x in V, counted with multiplicity, such that some q in Q satisfies |x−q| < |x−p| for every p in P. Ties go to P. -/
noncomputable def voronoi_line_reply_score (V : Multiset ℝ) (P Q : Finset ℝ) : ℕ :=
  (V.filter (fun x => ∃ q ∈ Q, ∀ p ∈ P, |x-q| < |x-p|)).card
