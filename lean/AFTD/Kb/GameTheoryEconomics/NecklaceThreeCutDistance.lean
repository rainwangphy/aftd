import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceThreeCutWalk

/-!
# necklace_three_cut_distance

Topic: fair_division   Node: c9f0c546da6f

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

The distance D(w) of a two-color necklace word w : List Bool is the infimum in WithTop ℕ of the lengths k of walks through fair bisections with at most 3 cuts from some fair bisection to its complement (p.map not), taking the value ⊤ if no such walk exists.
-/

/-- The minimum number of flips to walk from some fair bisection to its complement through fair bisections with at most three cuts. -/
noncomputable def necklace_three_cut_distance (w : List Bool) : WithTop ℕ :=
  sInf { (m : WithTop ℕ) | ∃ k : ℕ, m = (k : WithTop ℕ) ∧ ∃ p : List Bool, necklace_three_cut_walk w p (p.map not) k }
