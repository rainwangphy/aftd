import AFTD.Prelude

/-!
# submodular_permutation_greedy_state

Topic: submodular   Node: 0a4c00e0663b

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.1, Algorithm 1

For a function f : Finset (Fin n) → ℝ and a permutation π : Equiv.Perm (Fin n), submodular_permutation_greedy_state f π is defined recursively for t : ℕ: it is ∅ at t = 0; at step t + 1, if t < n and f (insert (π ⟨t, h⟩) S) > f S (where S is the state at step t), it is insert (π ⟨t, h⟩) S, otherwise S; and if t ≥ n, it remains S.
-/

/-- Intermediate state of the greedy algorithm along a permutation. -/
noncomputable def submodular_permutation_greedy_state {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : ℕ → Finset (Fin n)
| 0 => ∅
| t + 1 =>
  if h : t < n then
    let e := π ⟨t, h⟩
    let S := submodular_permutation_greedy_state f π t
    if f S < f (insert e S) then insert e S else S
  else
    submodular_permutation_greedy_state f π t
