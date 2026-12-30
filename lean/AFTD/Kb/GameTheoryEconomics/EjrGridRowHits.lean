import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_grid_row_hits

Topic: social_choice   Node: 50f67c152606

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

If every purchase splits as a row and a column, disjoint rows are disjoint from all columns, and the list stays inside the family, each row has a constant purchase degree. Row degrees can be chosen to sum to the list length.
-/

open Finset EJRThree

theorem ejr_grid_row_hits {n : ℕ} {X Y F : Finset (Finset (Fin n))} {M : Blocks n}
    (pair : ∀ B ∈ X, ∀ C ∈ X, B ≠ C → Disjoint B C)
    (cross : ∀ B ∈ X, ∀ C ∈ Y, Disjoint B C)
    (splitF : ∀ G ∈ F, ∃ B ∈ X, ∃ C ∈ Y, G = B ∪ C)
    (ins : inside F M) :
    ∃ d : Finset (Fin n) → ℕ, (∑ B ∈ X, d B) = M.length ∧
      ∀ B ∈ X, ∀ i ∈ B, deg M i = d B := by
  induction M with
  | nil =>
    exact ⟨fun _ => 0, by simp, by simp [EJRThree.nil]⟩
  | cons G M ih =>
    obtain ⟨d, total, hits⟩ := ih (fun H h => ins H (List.mem_cons_of_mem _ h))
    obtain ⟨B, bx, C, cy, rfl⟩ := splitF G (ins G (by simp))
    refine ⟨fun A => d A + if A = B then 1 else 0, ?_, ?_⟩
    · simp [sum_add_distrib, total, bx]
    intro A ax i ia
    rw [EJRThree.more, hits A ax i ia]
    by_cases e : A = B
    · subst A
      simp [ia]
    have ib : i ∉ B := disjoint_left.mp (pair A ax B bx e) ia
    have ic : i ∉ C := disjoint_left.mp (cross A ax C cy) ia
    simp [e, ib, ic]
