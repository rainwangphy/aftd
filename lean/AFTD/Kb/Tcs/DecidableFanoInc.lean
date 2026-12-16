import AFTD.Prelude
import AFTD.Kb.Tcs.FanoLines

/-!
# decidableFanoInc

Topic: graphs   Node: 9128d77cd839

Provenance: formalization of a published result. Source: folklore

Incidence in the Fano plane is decidable.
-/

/-- Decidability of incidence in the Fano plane. -/
instance decidableFanoInc (p : Fin 7) (b : Fin 7) : Decidable (p ∈ fanoLines b) := inferInstanceAs (Decidable (p ∈ fanoLines b))
