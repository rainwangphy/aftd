import AFTD.Prelude
import AFTD.Kb.Tcs.BookPatternMemOrbit
import AFTD.Kb.Tcs.BookPatternOrbit

/-!
# book_pattern_orbit_eq_iff

Topic: graphs   Node: 8fd2ceb49907

Provenance: helper lemma. OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Verify the orbit encoding in the equivalence count.

For relations P and Q on Sym2 (Fin n), book_pattern_orbit P equals book_pattern_orbit Q if and only if P belongs to book_pattern_orbit Q.
-/

theorem book_pattern_orbit_eq_iff {n : ℕ} (P Q : Set (Sym2 (Fin n) × Sym2 (Fin n))) :
    book_pattern_orbit P = book_pattern_orbit Q ↔ P ∈ book_pattern_orbit Q := by
  refine ⟨fun e => e ▸ book_pattern_mem_orbit P, ?_⟩
  have trans {U V W : Set (Sym2 (Fin n) × Sym2 (Fin n))} (a : U ∈ book_pattern_orbit V)
      (b : V ∈ book_pattern_orbit W) : U ∈ book_pattern_orbit W := by
    obtain ⟨f,rfl⟩ := a
    obtain ⟨g,rfl⟩ := b
    refine ⟨f.trans g, ?_⟩
    ext p
    change (Sym2.map (g ∘ f) p.1, Sym2.map (g ∘ f) p.2) ∈ W ↔
      (Sym2.map g (Sym2.map f p.1), Sym2.map g (Sym2.map f p.2)) ∈ W
    rw [Sym2.map_map, Sym2.map_map]
  intro h
  have rev : Q ∈ book_pattern_orbit P := by
    obtain ⟨g,rfl⟩ := h
    refine ⟨g.symm, ?_⟩
    ext p
    change (Sym2.map g (Sym2.map g.symm p.1), Sym2.map g (Sym2.map g.symm p.2)) ∈ Q ↔ p ∈ Q
    have inv : (g ∘ g.symm : Fin n → Fin n) = id := funext fun x => g.apply_symm_apply x
    rw [Sym2.map_map, Sym2.map_map, inv, Sym2.map_id]
    rfl
  exact Set.Subset.antisymm (fun _ a => trans a h) (fun _ a => trans a rev)
