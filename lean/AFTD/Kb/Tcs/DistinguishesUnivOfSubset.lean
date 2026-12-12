import AFTD.Prelude
import AFTD.Kb.Tcs.Distinguishes

/-!
# distinguishes_univ_of_subset

Topic: combinatorics   Node: 15bebc8d0d5c

Provenance: helper lemma. arXiv:2612.16887 (A Short Combinatorial Proof of the Eventown Theorem), Section 2

Let X be a finite set and let F be a family of finite sets such that every A ∈ F satisfies A ⊆ X. Then X distinguishes F.
-/

/-- The ambient set distinguishes any family of its subsets. -/
theorem distinguishes_univ_of_subset {α : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (Finset α)) (hFX : ∀ A ∈ F, A ⊆ X) :
    Distinguishes F X := by
  intro A hA B hB hEq
  have hAX : A ∩ X = A := Finset.inter_eq_left.mpr (hFX A hA)
  have hBX : B ∩ X = B := Finset.inter_eq_left.mpr (hFX B hB)
  rwa [hAX, hBX] at hEq
