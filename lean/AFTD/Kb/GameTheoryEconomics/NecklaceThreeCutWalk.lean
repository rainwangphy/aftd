import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceIsFairBisection
import AFTD.Kb.GameTheoryEconomics.NecklaceCuts
import AFTD.Kb.GameTheoryEconomics.NecklaceIsFlip

/-!
# necklace_three_cut_walk

Topic: fair_division   Node: 4a2108be7ca1

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

Given a two-color necklace word w : List Bool and two bisection indicator lists p, q : List Bool, necklace_three_cut_walk w p q m asserts the existence of a sequence of bisection indicator lists W : Fin (m + 1) → List Bool with W 0 = p and W (Fin.last m) = q such that every W i is a fair bisection of w with at most 3 cuts, and every consecutive pair W i.castSucc and W i.succ differs by a flip in w.
-/

/-- A walk of length m between bisections p and q through fair bisections with at most three cuts. -/
def necklace_three_cut_walk (w : List Bool) (p q : List Bool) (m : ℕ) : Prop :=
  ∃ W : Fin (m + 1) → List Bool,
    W 0 = p ∧ W (Fin.last m) = q ∧
    (∀ i : Fin (m + 1), necklace_is_fair_bisection w (W i) ∧ necklace_cuts (W i) ≤ 3) ∧
    (∀ i : Fin m, necklace_is_flip w (W i.castSucc) (W i.succ))
