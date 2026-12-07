import AFTD.Prelude

/-!
# IsCoolingSequence

Topic: combinatorics   Node: 576d24d85f99

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 1

For a finite graph G and a sequence C of k + 1 vertex finsets from C 0 = ∅ to C k = Finset.univ, C is a cooling sequence of length k if at each step i < k, C i is not univ, and C (i + 1) equals univ if the closed neighborhood of C i is univ, or the union of that closed neighborhood and a single new source vertex outside it.
-/

/-- Predicate for a valid cooling sequence of length k ending when all vertices are cooled. -/
def IsCoolingSequence {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (C : Fin (k + 1) → Finset V) : Prop :=
  C 0 = ∅ ∧ C (Fin.last k) = Finset.univ ∧
  ∀ i : Fin k,
    C i.castSucc ≠ Finset.univ ∧
    let N_C := C i.castSucc ∪ Finset.filter (fun v => v ∉ C i.castSucc ∧ ∃ u ∈ C i.castSucc, G.Adj u v) Finset.univ
    if N_C = Finset.univ then C i.succ = Finset.univ
    else ∃ s, s ∉ N_C ∧ C i.succ = N_C ∪ {s}
