import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineOrientationSequence

/-!
# total_edge_flips

Topic: data_structures   Node: 47c7de384046

Provenance: formalization of a published result. Source: arXiv:2612.27990, Section 2

For an OfflineOrientationSequence seq on graph H with parameters L, R, σ, b, total_edge_flips is the sum over all update steps t : Fin seq.T of the number of edges e in seq.E_t t.castSucc ∩ seq.E_t t.succ that are reversed between step t.castSucc and step t.succ (where an edge s(u, v) is reversed if it is directed u -> v at t.castSucc and v -> u at t.succ, or vice versa).
-/

/-- The total number of edge flips F incurred across all updates by an offline orientation sequence. -/
def total_edge_flips {V : Type*} [DecidableEq V] [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {L R : Finset V} {σ : List V} {b : ℕ}
    (seq : OfflineOrientationSequence H L R σ b) : ℕ :=
  ∑ t : Fin seq.T,
    ((seq.E_t t.castSucc ∩ seq.E_t t.succ).filter (fun e =>
      Sym2.lift ⟨fun u v => (seq.O t.castSucc u v && seq.O t.succ v u) ||
                            (seq.O t.castSucc v u && seq.O t.succ u v), by
        intro a b
        simp [Bool.or_comm]⟩ e)).card
