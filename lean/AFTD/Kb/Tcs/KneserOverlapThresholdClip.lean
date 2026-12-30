import AFTD.Prelude

/-!
# kneser_overlap_threshold_clip

Topic: combinatorics   Node: 9542ede6c66d

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For a natural function a on traces satisfying a(T) ≤ a(U) + |U minus T| and any natural m, there exists b satisfying the same inequalities with b ≤ a and b(T) + b(T complement) ≤ m+1. Whenever x ≥ a(T) and x + a(T complement) > m, also x + b(T complement) > m.
-/

open Finset in
theorem kneser_overlap_threshold_clip {m l : ℕ} (a : Finset (Fin l) → ℕ)
    (ha : ∀ T U, a T ≤ a U + (U \ T).card) :
    ∃ b : Finset (Fin l) → ℕ,
      (∀ T, b T + b Tᶜ ≤ m+1) ∧
      (∀ T U, b T ≤ b U + (U \ T).card) ∧
      (∀ T, b T ≤ a T) ∧
      (∀ T x, a T ≤ x → m < x + a Tᶜ → m < x + b Tᶜ) := by
  let b (T : Finset (Fin l)) := min (a T) (max ((m+1)/2) (m+1 - a Tᶜ))
  refine ⟨b,?_,?_,fun _ => min_le_left _ _,?_⟩
  · intro T
    simp only [b,compl_compl]
    omega
  · intro T U
    have h := ha T U
    have h' := ha Uᶜ Tᶜ
    rw [show Tᶜ \ Uᶜ = U \ T by ext; simp [and_comm]] at h'
    unfold b
    omega
  · intro T x h h'
    simp only [b,compl_compl]
    omega
