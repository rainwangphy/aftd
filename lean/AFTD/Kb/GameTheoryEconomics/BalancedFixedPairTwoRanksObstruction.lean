import AFTD.Prelude

/-!
# balanced_fixed_pair_two_ranks_obstruction

Topic: fair_division   Node: 687f8a06a180

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiment 91395. With pairs selected in advance, neither small rank rules out an entirely forbidden row.

On two rows and four tails there exist disjoint high and forbidden sets per row and a three-point pool with at most one high point in the pool per row. Neither label admits an injective assignment, and no injective assignment avoids forbidden tails.
-/

open Finset

theorem balanced_fixed_pair_two_ranks_obstruction :
    ∃ (H L : Fin 2 → Finset (Fin 4)) (Z : Finset (Fin 4)),
      Z.card = 3 ∧ (∀ i, Disjoint (H i) (L i) ∧ (H i ∩ Z).card ≤ 1) ∧
      (¬ ∃ f : Fin 2 → Fin 4, Function.Injective f ∧ ∀ i, f i ∈ H i) ∧
      (¬ ∃ f : Fin 2 → Fin 4, Function.Injective f ∧ ∀ i, f i ∈ L i) ∧
      ¬ ∃ f : Fin 2 → Fin 4, Function.Injective f ∧ ∀ i, f i ∉ L i := by
  let H : Fin 2 → Finset (Fin 4) := ![{0,1},∅]
  let L : Fin 2 → Finset (Fin 4) := ![∅,univ]
  refine ⟨H,L,{1,2,3},by decide,by decide,?_,?_,?_⟩
  · rintro ⟨f,_,hf⟩
    exact notMem_empty _ (show f 1 ∈ (∅ : Finset (Fin 4)) from hf 1)
  · rintro ⟨f,_,hf⟩
    exact notMem_empty _ (show f 0 ∈ (∅ : Finset (Fin 4)) from hf 0)
  · rintro ⟨f,_,hf⟩
    exact hf 1 (show f 1 ∈ (univ : Finset (Fin 4)) from mem_univ _)
