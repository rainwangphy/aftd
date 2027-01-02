import AFTD.Prelude
import AFTD.Kb.Tcs.BookDiagonalPattern
import AFTD.Kb.Tcs.BookDiagonalPatternRelabel

/-!
# book_diagonal_pattern_eq_iff

Topic: graphs   Node: 9efcc644c199

Provenance: helper lemma. OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Verify that the relation records exactly the fixed-vertex convention, even when some pages are unused.

For assignments D and E on Sym2 (Fin n) with page labels in Fin k, their diagonal patterns are equal if and only if there is a permutation of Fin k sending D e to E e for every edge e of the complement of the cycle graph.
-/

theorem book_diagonal_pattern_eq_iff {n k : ℕ} (D E : Sym2 (Fin n) → Fin k) :
    book_diagonal_pattern E = book_diagonal_pattern D ↔
      ∃ σ : Equiv.Perm (Fin k), ∀ e ∈ (SimpleGraph.cycleGraph n)ᶜ.edgeSet, E e = σ (D e) := by
  classical
  refine ⟨fun eq => ?_, fun ⟨σ,h⟩ => book_diagonal_pattern_relabel D E σ h⟩
  let S := (SimpleGraph.cycleGraph n)ᶜ.edgeSet
  have he {e f : Sym2 (Fin n)} (a : e ∈ S) (b : f ∈ S) : E e = E f ↔ D e = D f := by
    have h := Set.ext_iff.mp eq (e,f)
    simpa [book_diagonal_pattern, S, a, b] using h
  let U := D '' S
  have hex (i : U) : ∃ e ∈ S, D e = i.val := i.property
  choose r hr hr' using hex
  have inj : Function.Injective (fun i : U => E (r i)) := by
    intro i j h
    apply Subtype.ext
    rw [← hr' i, ← hr' j]
    exact (he (hr i) (hr j)).mp h
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : U => i.val)
    (fun i : U => E (r i)) Subtype.val_injective inj
  refine ⟨σ, fun e a => ?_⟩
  let i : U := ⟨D e, e, a, rfl⟩
  exact ((he a (hr i)).mpr (hr' i).symm).trans (hσ i).symm
