import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSerialObstruction

/-!
# balanced_pair_pareto_support_obstruction

Topic: fair_division   Node: b87ac5f28665

Provenance: helper lemma. IN-3256, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. Obstruction to choosing a maximally supported Pareto placement in the balanced_pair_single_bad approach. Uses the pair types and counts in balanced_pair_serial_obstruction and the profile from experiments 88574 and 88576.

Take four A, three B and two C items. The three score rows on AA, AB, AC, BB, BC, CC are (3,1,2,4,4,0), (3,4,1,4,0,1) and (1,3,2,5,2,0). Each edge can be extended somewhere in the full multiset without lowering its owner's score on either new edge. The placements (AA,AB,BB), (BC,AA,BB) and (BC,AB,AB) are Pareto optimal for own pair scores. In the first placement some owner can extend its pair with an actual spare without lowering its score on either new edge. No owner has this support in the third placement, in which every spare is safe at every pair. In every Pareto-optimal placement with any such support some observer strictly prefers all three edges on extending a chosen pair by a spare type with at least two copies left.
-/

open Priority3145
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Front3256

def edge3256 : Fin 3 → Fin 6 → ℕ := ![![3,1,2,4,4,0],![3,4,1,4,0,1],![1,3,2,5,2,0]]
def spareScore3256 (i : Fin 3) (x : Fin 6) (d : Fin 3) :=
  min (edge3256 i x) (min (edge3256 i (code (fstT x) d)) (edge3256 i (code (sndT x) d)))
def rows3256 : Fin 3 → Choice := ![![0,1,3],![4,0,3],![4,1,1]]
abbrev dominates3256 (D C : Choice) :=
  (∀ i, edge3256 i (C i) ≤ edge3256 i (D i)) ∧ (∃ i, edge3256 i (C i) < edge3256 i (D i))
def efficient3256 (C : Choice) := valid C ∧ ∀ D : Choice, valid D → ¬ dominates3256 D C
abbrev backed3256 (C : Choice) :=
  ∃ i d, used C d < cap d ∧ edge3256 i (C i) ≤ spareScore3256 i (C i) d
abbrev blocked3256 (C : Choice) :=
  ∃ d, used C d + 2 ≤ cap d ∧ ∃ i j, edge3256 i (C i) < spareScore3256 i (C j) d

lemma frontTable3256 : ∀ a b c : Fin 6, valid ![a,b,c] →
    (∀ i, ¬ dominates3256 ![a,b,c] (rows3256 i)) ∧
    ((∀ i, ¬ dominates3256 (rows3256 i) ![a,b,c]) → backed3256 ![a,b,c] → blocked3256 ![a,b,c]) := by
  decide +kernel
end Front3256
open Front3256

theorem balanced_pair_pareto_support_obstruction :
    (∀ i x, ∃ d, qty x d < cap d ∧ spareScore3256 i x d = edge3256 i x) ∧
    (∀ i, efficient3256 (rows3256 i)) ∧ backed3256 (rows3256 0) ∧
    (¬ backed3256 (rows3256 2)) ∧
    (∀ d, used (rows3256 2) d < cap d → ∀ i j, spareScore3256 i (rows3256 2 j) d ≤ edge3256 i (rows3256 2 i)) ∧
    ∀ C : Choice, efficient3256 C → backed3256 C → blocked3256 C := by
  have tab (C : Choice) (ok : valid C) :
      (∀ i, ¬ dominates3256 C (rows3256 i)) ∧
      ((∀ i, ¬ dominates3256 (rows3256 i) C) → backed3256 C → blocked3256 C) := by
    have f := frontTable3256 (C 0) (C 1) (C 2)
    rw [Priority3145.rows C] at f
    exact f ok
  have legal : ∀ i, valid (rows3256 i) := by decide +kernel
  refine ⟨by decide +kernel,fun i => ⟨legal i,fun C ok => (tab C ok).1 i⟩,
    by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact fun C h => (tab C h.1).2 (fun i => h.2 _ (legal i))
