import AFTD.Prelude

/-!
# component_root_neighbors

Topic: combinatorics   Node: a6ffa5186eda

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:1479

Given a type α with a Fintype instance, a simple graph T on α, and finite subsets R and I_C of α, component_root_neighbors T R I_C is defined as the subset (Finset α) of elements r ∈ R for which there exists some v ∈ I_C such that r is adjacent to v in T.
-/

open Classical in
/-- The Finset of root neighbors of I_C in R. -/
noncomputable def component_root_neighbors {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) (I_C : Finset α) : Finset α := R.filter (fun r => ∃ v ∈ I_C, T.Adj r v)
