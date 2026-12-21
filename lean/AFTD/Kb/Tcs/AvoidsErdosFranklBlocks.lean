import AFTD.Prelude

/-!
# avoids_erdos_frankl_blocks

Topic: combinatorics   Node: c7a45084f6b9

Provenance: formalization of a published result. Source: arXiv:2612.29659, Section 1

A family F of subsets of α avoids all Erdős-Frankl blocks of admissible radii if for every j ≥ 0 with r * j ≤ d and every (t + r * j)-element subset B of α, there exists A ∈ F with |B \ A| > j.
-/

/-- A family F avoids all Erdős-Frankl blocks if for every j with r*j ≤ d and every (t + r*j)-set B, some A in F has |B \ A| > j. -/
def avoids_erdos_frankl_blocks {α : Type*} [DecidableEq α] (r t d : ℕ)
    (F : Finset (Finset α)) : Prop := ∀ j : ℕ, r * j ≤ d → ∀ B : Finset α, B.card = t + r * j →
    ∃ A ∈ F, j < (B \ A).card
