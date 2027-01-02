import AFTD.Prelude
import AFTD.Kb.Tcs.BookPatternOrbit
import AFTD.Kb.Tcs.BookPatternMemOrbit
import AFTD.Kb.Tcs.OptimalBookPatterns

/-!
# optimal_book_pattern_orbit_bounds

Topic: graphs   Node: b97221f8af35

Provenance: helper lemma. OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Comparison of the counts in Theorems 20(b) and 24. This uses just the group size, without the stabilizer refinement of Theorem 25.

For all natural n and k, the number of distinct book_pattern_orbit images of optimal_book_patterns n k is at most the number of optimal patterns, which in turn is at most the number of distinct images times the cardinality of the type of isomorphisms of the cycle graph on Fin n to itself.
-/

theorem optimal_book_pattern_orbit_bounds (n k : ℕ) :
    (book_pattern_orbit '' optimal_book_patterns n k).ncard ≤ (optimal_book_patterns n k).ncard ∧
    (optimal_book_patterns n k).ncard ≤ (book_pattern_orbit '' optimal_book_patterns n k).ncard *
      Nat.card (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) := by
  classical
  let : Finite (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n) := DFunLike.finite _
  refine ⟨Set.ncard_image_le (Set.toFinite _), ?_⟩
  let S := optimal_book_patterns n k
  let A := book_pattern_orbit '' S
  let G := (Set.univ : Set (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n))
  let rep := Function.invFun (@book_pattern_orbit n)
  let f := fun (z : Set (Set (Sym2 (Fin n) × Sym2 (Fin n))) × (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n)) =>
    {p : Sym2 (Fin n) × Sym2 (Fin n) | (Sym2.map z.2 p.1, Sym2.map z.2 p.2) ∈ rep z.1}
  have sub : S ⊆ f '' (A ×ˢ G) := by
    intro P hP
    have hp : P ∈ book_pattern_orbit (rep (book_pattern_orbit P)) := by
      unfold rep
      rw [Function.invFun_eq (f := @book_pattern_orbit n) ⟨P,rfl⟩]
      exact book_pattern_mem_orbit P
    obtain ⟨g, hg⟩ := hp
    exact ⟨(book_pattern_orbit P,g), ⟨⟨P,hP,rfl⟩, Set.mem_univ _⟩, hg⟩
  have bound := (Set.ncard_le_ncard sub).trans (Set.ncard_image_le (Set.toFinite _))
  unfold G at bound
  rw [Set.ncard_prod, Set.ncard_univ] at bound
  exact bound
