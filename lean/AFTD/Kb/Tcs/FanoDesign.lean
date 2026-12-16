import AFTD.Prelude
import AFTD.Kb.Tcs.SymmetricDesign
import AFTD.Kb.Tcs.FanoLines
import AFTD.Kb.Tcs.DecidableFanoInc
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# fanoDesign

Topic: graphs   Node: 50d5c4156430

Provenance: formalization of a published result. Source: folklore

The Fano plane PG(2, 2) is a symmetric 2-(7, 3, 1) design with block size 3.
-/

/-- The Fano plane as a symmetric 2-(7, 3, 1) design. -/
def fanoDesign : SymmetricDesign (Fin 7) (Fin 7) 3 where
  inc p b := p ∈ fanoLines b
  decInc := inferInstance
  block_size := by decide
  point_deg := by decide
  unique_block := by decide
