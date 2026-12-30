import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleLinearRamsey
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_large_block_obstruction

Topic: fair_division   Node: 1ca4bbe5680d

Provenance: helper lemma. IN-3518, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiments 93053 and 93059 from IN-3445 and the family in obstruction3445.md. The conclusion of balanced_triple_linear_large can fail without its two-deletion packing hypothesis, even for a single block.

For every n at least five there is a block A of size 3n minus one on 4n points and a set S of n minus one marks. Triples meeting S have matching number below n. Every matching of n triples avoiding S contains a row inside A and leaves at least two points of A uncovered.
-/

open Finset

theorem balanced_triple_large_block_obstruction (n : ℕ) (hn : 5 ≤ n) :
    ∃ A S : Finset (Fin (4*n)), A.card = 3*n-1 ∧ S.card = n-1 ∧
      (∀ M : Finset (Finset (Fin (4*n))),
        (∀ e ∈ M, e.card = 3 ∧ (e ∩ S).Nonempty) →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n) ∧
      ∀ M : Finset (Finset (Fin (4*n))), M.card = n →
        (∀ e ∈ M, e.card = 3 ∧ ¬ (e ∩ S).Nonempty) →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
        (∃ e ∈ M, e ⊆ A) ∧ 2 ≤ (A \ M.biUnion id).card := by
  obtain ⟨A,_,ca⟩ := exists_subset_card_eq
    (show 3*n-1 ≤ (univ : Finset (Fin (4*n))).card by rw [card_univ,Fintype.card_fin]; omega)
  have cc : Aᶜ.card = n+1 := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨U,ua,cu⟩ := exists_subset_card_eq (show n-3 ≤ A.card by omega)
  obtain ⟨W,wa,cw⟩ := exists_subset_card_eq (show 2 ≤ Aᶜ.card by omega)
  have dw : Disjoint U W := disjoint_left.mpr fun _ hu hw => mem_compl.mp (wa hw) (ua hu)
  have cs : (U ∪ W).card = n-1 := by rw [card_union_of_disjoint dw]; omega
  refine ⟨A,U ∪ W,ca,cs,?_,?_⟩
  · intro M row sep
    have c := Linear3445.hits sep (U ∪ W) (fun e he => (row e he).2)
    omega
  intro M cm row sep
  constructor
  · by_contra! mixed
    have c := Linear3445.hits sep (Aᶜ \ W) (by
      intro e he
      obtain ⟨x,hx,ha⟩ := not_subset.mp (mixed e he)
      refine ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_compl.mpr ha,?_⟩⟩⟩
      exact fun hw => (row e he).2 ⟨x,mem_inter.mpr ⟨hx,mem_union_right U hw⟩⟩)
    rw [card_sdiff_of_subset wa] at c
    omega
  have sub : U ⊆ A \ M.biUnion id := by
    intro x hx
    refine mem_sdiff.mpr ⟨ua hx,?_⟩
    intro h
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp h
    exact (row e he).2 ⟨x,mem_inter.mpr ⟨hxe,mem_union_left W hx⟩⟩
  exact le_trans (by omega : 2 ≤ U.card) (card_le_card sub)
