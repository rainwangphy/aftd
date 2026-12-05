import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidSymmetricExchangeStep

/-!
# matroid_reachable_in

Topic: combinatorics   Node: 7865e505ab13

Provenance: formalization of a published result. Source: arXiv:2612.05473 Section 2

A sequence X can be transformed into Y in m symmetric exchanges in M if there exists a sequence seq : Fin (m + 1) → Fin k → Set α such that seq 0 = X, seq ⟨m, _⟩ = Y, each seq t i is a base of M, and for each step s : Fin m, seq ⟨s.1 + 1, _⟩ is obtained from seq ⟨s.1, _⟩ by a symmetric exchange step in M.
-/

/-- A basis sequence X can be transformed into Y in m symmetric exchanges in M. -/
def matroid_reachable_in {α : Type*} (M : Matroid α) {k : ℕ} (m : ℕ)
    (X Y : Fin k → Set α) : Prop := ∃ (seq : Fin (m + 1) → Fin k → Set α),
    seq 0 = X ∧ seq ⟨m, Nat.lt_succ_self m⟩ = Y ∧
    (∀ (t : Fin (m + 1)) (i : Fin k), M.IsBase (seq t i)) ∧
    ∀ (s : Fin m), matroid_symmetric_exchange_step M
      (seq ⟨s.1, Nat.lt_trans s.2 (Nat.lt_succ_self m)⟩)
      (seq ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩)
