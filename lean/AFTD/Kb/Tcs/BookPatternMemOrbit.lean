import AFTD.Prelude
import AFTD.Kb.Tcs.BookPatternOrbit

/-!
# book_pattern_mem_orbit

Topic: graphs   Node: 36f008f10c0a

Provenance: helper lemma. OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Identity symmetry for the equivalence count.

Every relation P on Sym2 (Fin n) belongs to book_pattern_orbit P.
-/

theorem book_pattern_mem_orbit {n : ℕ} (P : Set (Sym2 (Fin n) × Sym2 (Fin n))) :
    P ∈ book_pattern_orbit P := by
  refine ⟨SimpleGraph.Iso.refl, ?_⟩
  ext p
  change (Sym2.map (fun x : Fin n => x) p.1, Sym2.map (fun x : Fin n => x) p.2) ∈ P ↔ p ∈ P
  rw [Sym2.map_id']
  rfl
