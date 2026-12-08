import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056BalancedBinaryTernaryPacking
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs

/-!
# op1056_ternary_multiplicity_at_most_five

Topic: combinatorics   Node: 8bc137195a3e

Provenance: original. Related work: OP-1056, https://arxiv.org/html/2611.03956 §5.2. Apply the balanced three-row versus four-row obstruction with m equal to the ceiling of (2b+c)/6. If c≥6 the required covering inequality follows, for every binary count b.

Well-coveredness of every positive power of a finite Cartesian product of complete graphs of sizes at least two forces at most five ternary factors, irrespective of all remaining alphabets.
-/

open Finset in
theorem op1056_ternary_multiplicity_at_most_five (t : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (univ.filter (fun i => a i=3)).card ≤ 5 := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  have eq : B∪T=L := by
    ext i; simp only [B,T,L,mem_union,mem_filter,mem_univ,true_and]; have := lo i; omega
  have dis : Disjoint B T := Finset.disjoint_left.mpr (fun i hb ht => by
    have a2 : a i=2 := (mem_filter.mp hb).2; have a3 : a i=3 := (mem_filter.mp ht).2; omega)
  have count : L.card=B.card+T.card := by rw [←eq,card_union_of_disjoint dis]
  by_contra! high
  change 5 < T.card at high
  let m:=(2*B.card+T.card+5)/6
  apply op1056_balanced_binary_ternary_packing t m a lo (by dsimp [m]; omega)
    (by change 2*B.card+T.card ≤ 6*m; dsimp [m]; omega) _ wc
  change 3*m < L.card
  dsimp [m]; omega
