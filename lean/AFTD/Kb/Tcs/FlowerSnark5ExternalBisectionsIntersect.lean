import AFTD.Prelude
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.FlowerSnark5
import AFTD.Kb.Tcs.TenVertexNoExternalBisection
import AFTD.Kb.Tcs.FlowerSnark5Vertex
import AFTD.Kb.Tcs.C

/-!
# flower_snark_5_external_bisections_intersect

Topic: graphs   Node: ef5eed26d380

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Step towards the criterion for cyclically four-edge-connected cubic graphs.

Any two external bisections of J₅ have a common edge whose ends lie on the same side in each bisection.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace CutTriple
def twenty : Steps (FlowerSnark5Vertex) :=
  [(.d 4, [(.c 0, .a 0, .d 4), (.c 0, .c 1, .d 4), (.d 3, .a 3, .d 4), (.d 3, .d 2, .d 4), (.a 4, .b 4, .d 4), (.a 4, .c 4, .d 4), (.d 4, .a 4, .d 3), (.d 4, .a 4, .c 0), (.d 4, .d 3, .c 0)]),
   (.c 4, [(.d 0, .a 0, .c 4), (.d 0, .c 4, .d 1), (.c 3, .a 3, .c 4), (.c 3, .c 2, .c 4), (.a 4, .b 4, .c 4), (.c 4, .a 4, .c 3), (.c 4, .a 4, .d 0), (.c 4, .c 3, .d 0)]),
   (.b 4, [(.b 0, .a 0, .b 4), (.b 0, .b 1, .b 4), (.b 3, .a 3, .b 4), (.b 3, .b 2, .b 4), (.b 4, .a 4, .b 3), (.b 4, .a 4, .b 0), (.b 4, .b 3, .b 0)]),
   (.a 4, []),
   (.d 3, [(.d 2, .a 2, .d 3), (.d 2, .d 1, .d 3), (.a 3, .b 3, .d 3), (.a 3, .c 3, .d 3), (.d 3, .a 3, .d 2)]),
   (.c 3, [(.c 2, .a 2, .c 3), (.c 2, .c 1, .c 3), (.a 3, .b 3, .c 3), (.c 3, .a 3, .c 2)]),
   (.b 3, [(.b 2, .a 2, .b 3), (.b 2, .b 1, .b 3), (.b 3, .a 3, .b 2)]),
   (.a 3, []),
   (.d 2, [(.d 1, .a 1, .d 2), (.d 1, .d 0, .d 2), (.a 2, .b 2, .d 2), (.a 2, .c 2, .d 2), (.d 2, .a 2, .d 1)]),
   (.c 2, [(.c 1, .a 1, .c 2), (.c 1, .c 0, .c 2), (.a 2, .b 2, .c 2), (.c 2, .a 2, .c 1)]),
   (.b 2, [(.b 1, .a 1, .b 2), (.b 1, .b 0, .b 2), (.b 2, .a 2, .b 1)]),
   (.a 2, []),
   (.d 1, [(.d 0, .a 0, .d 1), (.a 1, .b 1, .d 1), (.a 1, .c 1, .d 1), (.d 1, .a 1, .d 0)]),
   (.c 1, [(.c 0, .a 0, .c 1), (.a 1, .b 1, .c 1), (.c 1, .a 1, .c 0)]),
   (.b 1, [(.b 0, .a 0, .b 1), (.b 1, .a 1, .b 0)]),
   (.a 1, []),
   (.d 0, [(.a 0, .b 0, .d 0), (.a 0, .c 0, .d 0)]),
   (.c 0, [(.a 0, .b 0, .c 0)]),
   (.b 0, []),
   (.a 0, [])]
def rim : List (FlowerSnark5Vertex × FlowerSnark5Vertex) :=
  [(.a 0, .b 0), (.a 0, .c 0), (.a 0, .d 0), (.a 1, .b 1), (.a 1, .c 1), (.a 1, .d 1), (.a 2, .b 2), (.a 2, .c 2), (.a 2, .d 2), (.a 3, .b 3), (.a 3, .c 3), (.a 3, .d 3), (.a 4, .b 4), (.a 4, .c 4), (.a 4, .d 4), (.b 0, .b 1), (.b 1, .b 2), (.b 2, .b 3), (.b 3, .b 4), (.b 4, .b 0), (.c 0, .c 1), (.c 1, .c 2), (.c 2, .c 3), (.c 3, .c 4), (.c 4, .d 0), (.d 0, .d 1), (.d 1, .d 2), (.d 2, .d 3), (.d 3, .d 4), (.d 4, .c 0)]
end CutTriple
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

open CutTriple in
theorem flower_snark_5_external_bisections_intersect
    (c d : FlowerSnark5Vertex → Bool)
    (hc : is_external_bisection flower_snark_5 c)
    (hd : is_external_bisection flower_snark_5 d) :
    ∃ x y, flower_snark_5.Adj x y ∧ c x = c y ∧ d x = d y := by
  letI : DecidableRel flower_snark_5.Adj := by unfold flower_snark_5; infer_instance
  have get := fun {f : FlowerSnark5Vertex → Bool} (hf : is_external_bisection flower_snark_5 f) =>
    complete twenty (G:=flower_snark_5) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf
  have edges : (rim.all fun p => decide (flower_snark_5.Adj p.1 p.2)) = true := by decide +kernel
  have hit : overlaps twenty rim = true := by decide +kernel
  obtain ⟨p,hp,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hit c (get hc)) d (get hd))
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  exact ⟨p.1,p.2,of_decide_eq_true (List.all_eq_true.mp edges p hp), q⟩
