import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy

/-!
# policyStateSeq

Topic: online_algorithms   Node: 2e2eb83e8502

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 7

For a bounded-memory policy P on n items with B bits, arrival permutation σ on Fin n, and value sequence v : Fin n → NNReal, policyStateSeq P σ v is the function Nat → Fin (2^B) defined recursively by P.init at step 0, and at step t + 1 taking P.transition applied to the previous state at t, arrival step t, item label σ t, and value v t when t < n, and P.init otherwise.
-/

/-- The deterministic sequence of memory states visited by a policy under a given value realization. -/
def policyStateSeq {n B : ℕ} (P : BoundedMemoryPolicy n B) (σ : Equiv.Perm (Fin n))
    (v : Fin n → NNReal) : ℕ → Fin (2^B)
| 0 => P.init
| t + 1 =>
  if h : t < n then
    P.transition (policyStateSeq P σ v t) ⟨t, h⟩ (σ ⟨t, h⟩) (v ⟨t, h⟩)
  else P.init
