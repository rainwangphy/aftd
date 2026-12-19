import AFTD.Prelude
import AFTD.Kb.Tcs.FlowerCycleGraph
import AFTD.Kb.Tcs.StarStripGraph
import AFTD.Kb.Tcs.FlowerSnark5Vertex
import AFTD.Kb.Tcs.FlowerSnark5
import AFTD.Kb.Tcs.C

/-!
# flower_cycle_graph_five_iso

Topic: graphs   Node: 9a1c3d47fb26

Provenance: helper lemma. OP-3848. Compare arXiv:2612.24444, Theorem 1.12 on existence of a single 2-bisection. Application and consistency check for the star strip construction.

At five stars the strip with the transposed end matching is isomorphic to the specified twenty-vertex flower snark.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace StarStrip

def encode : FlowerSnark5Vertex → Fin 5 × Fin 4
  | .a i => (i,0)
  | .b i => (i,1)
  | .c i => (i,2)
  | .d i => (i,3)

def decode (x : Fin 5 × Fin 4) : FlowerSnark5Vertex :=
  ![FlowerSnark5Vertex.a x.1,.b x.1,.c x.1,.d x.1] x.2

local instance decide_strip_five : DecidableRel (flower_cycle_graph 5).Adj := by
    unfold flower_cycle_graph star_strip_graph; infer_instance
local instance decide_five : DecidableRel flower_snark_5.Adj := by unfold flower_snark_5; infer_instance

lemma encode_adj : ∀ x y, (flower_cycle_graph 5).Adj (encode x) (encode y) ↔
      flower_snark_5.Adj x y := by decide +kernel

end StarStrip

open StarStrip in
theorem flower_cycle_graph_five_iso : Nonempty (flower_snark_5 ≃g flower_cycle_graph 5) := by
  have l : ∀ x, decode (encode x) = x := by decide +kernel
  have r : ∀ x, encode (decode x) = x := by decide +kernel
  exact ⟨⟨⟨encode,decode,l,r⟩,fun {a b} => encode_adj a b⟩⟩
