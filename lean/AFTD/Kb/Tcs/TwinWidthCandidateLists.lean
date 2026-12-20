import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthSubsetOfCode

/-!
# twin_width_candidateLists

Topic: algorithms   Node: bf0e825ed711

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

The computable enumeration of all lists of length exactly B whose entries are subsets of Fin n: start with the empty list at B=0, and at each step cons on each of the 2^n subsets coded by its binary digit expansion.
-/

/-- Computable enumeration of all lists of B subsets of Fin n. -/
def twin_width_candidateLists (n : ℕ) : ℕ → List (List (Finset (Fin n))) := fun B => by
  induction B with
  | zero => exact [[]]
  | succ B ih =>
    exact ih.flatMap fun L =>
      ((List.finRange (2 ^ n)).map (twin_width_subset_of_code n)).map fun S => S :: L
