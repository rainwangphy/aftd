import AFTD.Prelude
import AFTD.Kb.Tcs.BookDiagonalPattern

/-!
# book_diagonal_pattern_relabel

Topic: graphs   Node: f01cea11843b

Provenance: helper lemma. OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Sanity check on the fixed-vertex counting convention.

Two assignments D and E on Sym2 (Fin n) to Fin k have identical diagonal patterns if E agrees with a permutation of the page labels of D on all edges of the complement of the cycle graph, with no conditions elsewhere.
-/

theorem book_diagonal_pattern_relabel {n k : ℕ} (D E : Sym2 (Fin n) → Fin k)
    (σ : Equiv.Perm (Fin k)) (h : ∀ e ∈ (SimpleGraph.cycleGraph n)ᶜ.edgeSet, E e = σ (D e)) :
    book_diagonal_pattern E = book_diagonal_pattern D := by
  ext p
  change (_ ∧ _ ∧ E p.1 = E p.2) ↔ (_ ∧ _ ∧ D p.1 = D p.2)
  constructor
  · rintro ⟨a,b,c⟩
    rw [h _ a, h _ b] at c
    exact ⟨a,b,σ.injective c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,by rw [h _ a, h _ b,c]⟩
