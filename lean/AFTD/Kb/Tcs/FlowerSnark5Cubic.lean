import AFTD.Prelude
import AFTD.Kb.Tcs.FlowerSnark5
import AFTD.Kb.Tcs.FlowerSnark5Vertex

/-!
# flower_snark_5_cubic

Topic: graphs   Node: 6eb1e1b3da66

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Step towards the criterion for cyclically four-edge-connected cubic graphs.

The flower snark J₅ has twenty vertices, each with three neighbours.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem flower_snark_5_cubic :
    Fintype.card FlowerSnark5Vertex = 20 ∧
    ∀ v, Nat.card ↑(flower_snark_5.neighborSet v) = 3 := by
  refine ⟨by decide +kernel,?_⟩
  letI : DecidableRel flower_snark_5.Adj := by unfold flower_snark_5; infer_instance
  intro v
  rw [Nat.card_eq_fintype_card]
  revert v
  decide +kernel
