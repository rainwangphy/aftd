import AFTD.Prelude
import AFTD.Kb.Tcs.Distinguishes
import AFTD.Kb.Tcs.DistinguishesComplementOfMinimal

/-!
# distinguishes_compl_of_minimal

Topic: combinatorics   Node: 7185373b8cf7

Provenance: formalization of a published result. Source: arXiv:2612.16887 (A Short Combinatorial Proof of the Eventown Theorem), Section 2

Let X be a finite set and let F be a family of subsets of X such that for all A, B ∈ F, the intersection cardinality |A ∩ B| is even. If S ⊆ X distinguishes F and no proper subset S' ⊂ S distinguishes F, then X \ S distinguishes F.
-/

/-- The complement of an inclusion-minimal distinguishing set distinguishes an Eventown family. -/
theorem distinguishes_compl_of_minimal {α : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (Finset α)) (hFX : ∀ A ∈ F, A ⊆ X)
    (heven : ∀ A ∈ F, ∀ B ∈ F, Even ((A ∩ B).card))
    (S : Finset α) (hSX : S ⊆ X) (hdist : Distinguishes F S)
    (hmin : ∀ S' ⊂ S, ¬ Distinguishes F S') :
    Distinguishes F (X \ S) := by first | exact distinguishes_complement_of_minimal | (apply distinguishes_complement_of_minimal <;> assumption) | (apply distinguishes_complement_of_minimal <;> simp_all) | simpa using distinguishes_complement_of_minimal | (simp only [Distinguishes] at *; first | exact distinguishes_complement_of_minimal | (apply distinguishes_complement_of_minimal <;> assumption) | (apply distinguishes_complement_of_minimal <;> simp_all) | simpa using distinguishes_complement_of_minimal)
