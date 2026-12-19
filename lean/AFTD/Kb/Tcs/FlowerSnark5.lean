import AFTD.Prelude
import AFTD.Kb.Tcs.FlowerSnark5Vertex

/-!
# flower_snark_5

Topic: graphs   Node: d99a0431dcd0

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Definition for the question.

The flower snark J₅ consists of five stars with centre aᵢ and leaves bᵢ,cᵢ,dᵢ for i from 0 to 4. Add the five-cycle in increasing b order and the ten-cycle through the c vertices followed by the d vertices, each in increasing order.
-/

/-- The flower snark J₅ consists of five stars with centre aᵢ and leaves bᵢ,cᵢ,dᵢ for i from 0 to 4. Add the five-cycle in increasing b order and the ten-cycle through the c vertices followed by the d vertices, each in increasing order. -/
def flower_snark_5 : SimpleGraph FlowerSnark5Vertex :=
  SimpleGraph.fromRel fun v w =>
    (match v, w with
     | .a i, .b j | .a i, .c j | .a i, .d j => i == j
     | .b i, .b j => i + 1 == j
     | .c i, .c j | .d i, .d j => i.val + 1 == j.val
     | .c i, .d j | .d i, .c j => i == 4 && j == 0
     | _, _ => false) = true
