import AFTD.Prelude
import AFTD.Kb.Tcs.IsPriceEightBase

/-!
# is_iterated_k35_obstruction

Topic: graphs   Node: e9a757b2b649

Provenance: formalization of a published result. Source: arXiv:2611.26556: 'Edge cuts of bounded degree in sparse graphs'

A simple graph G with roots a, b is an iterated K_{3,5} obstruction if its vertices decompose into an eight-vertex subset V₀ inducing the base obstruction on a, b with no exterior edges from its nonroots, plus a finite number of disjoint seven-vertex K_{3,5} attachments each identified with a or b at one degree-three vertex.
-/

open scoped Classical in
/-- Graphs obtained from the eight-vertex base by repeatedly attaching fresh copies of K_{3,5} at a or b. -/
def is_iterated_k35_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) : Prop := ∃ (V₀ : Finset V) (ha : a ∈ V₀) (hb : b ∈ V₀),
    V₀.card = 8 ∧
    is_price_eight_base (G.induce (↑V₀ : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ ∧
    (∀ v ∈ V₀, v ≠ a → v ≠ b → G.neighborFinset v ⊆ V₀) ∧
    ∃ (k : ℕ) (C U : Fin k → Finset V) (p : Fin k → V),
      (∀ i, p i = a ∨ p i = b) ∧
      (∀ i, Disjoint (C i) (U i)) ∧
      (∀ i, (C i).card = 3 ∧ (U i).card = 4) ∧
      (∀ i, Disjoint (C i ∪ U i) V₀) ∧
      (∀ i j, i ≠ j → Disjoint (C i ∪ U i) (C j ∪ U j)) ∧
      (Finset.univ : Finset V) = V₀ ∪ Finset.biUnion Finset.univ (fun i => C i ∪ U i) ∧
      (∀ i, ∀ c ∈ C i, G.neighborFinset c = insert (p i) (U i)) ∧
      (∀ i, ∀ u ∈ U i, G.neighborFinset u = C i)
