import AFTD.Prelude
import AFTD.Kb.Tcs.MRFA

/-!
# mrfa_accepts

Topic: automata   Node: 9a7068e41cd2

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 1

A word w : List α is accepted by an MRFA M if there exist an initial state q0 ∈ M.p0 and an accepting state qf ∈ M.accept such that w.foldlM (fun curr a => M.step a curr) q0 = some qf.
-/

/-- Language acceptance predicate for an MRFA. -/
def mrfa_accepts {α P : Type*} (M : MRFA α P) (w : List α) : Prop := ∃ q0 ∈ M.p0, ∃ qf ∈ M.accept, w.foldlM (fun curr a => M.step a curr) q0 = some qf
