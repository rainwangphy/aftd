import AFTD.Prelude

/-!
# lexicographic_round_robin

Topic: fair_division   Node: 9f502de5e243

Provenance: formalization of a published result. Source: arXiv:2612.50046 Section 3

The lexicographic round-robin allocation rule is the function taking n agents (with NeZero n), m goods, and a utility matrix u : Fin n → Fin m → ℝ, which selects via Classical.choose a permutation of Fin m lexicographically maximizing the utility vector under the 0-indexed cyclic turn order, and returns the allocation Fin m → Fin n mapping each good to the agent whose turn selected it.
-/

/-- The lexicographic round-robin allocation rule for indivisible goods. -/
noncomputable def lexicographic_round_robin (n : ℕ) [NeZero n] (m : ℕ)
    (u : Fin n → Fin m → ℝ) : Fin m → Fin n :=
  let p := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun p => toLex (fun q : Fin m => u ⟨q.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ (p q)))
    ⟨Equiv.refl (Fin m), Finset.mem_univ _⟩)
  fun g => ⟨(p.symm g).val % n, Nat.mod_lt _ (NeZero.pos n)⟩
