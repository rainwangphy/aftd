import AFTD.Prelude

/-!
# subsidy_own_marginal_gap

Topic: fair_division   Node: ddfc13c9f3b1

Provenance: original. Related work: OP-4525, IN-3117. Experiments 85304, 85309, 85311, 85314. Numerical certificate for the two cyclic menu representatives in the own-row greedy search.

With subset masks 0 through 15 in increasing order, take three natural-number value rows (0,14,6,14,10,15,14,21,8,14,14,21,21,21,21,21), (0,10,14,15,6,14,14,21,8,21,14,21,14,21,21,21) and (0,6,10,14,14,14,15,21,8,14,21,21,14,21,21,21). Each row starts at zero. Adding a missing bit has gain from 0 to 14, and if the old mask is nonempty the new value is at least 14 and the gain at most 13. Use columns at masks (9,2,4) for U and (5,2,8) for T. The identity uniquely maximizes permutation welfare for U and T with values 42 and 37 respectively. For U the largest gain over either singleton of the pair in row zero is 6, strictly below the gain in row one from switching its diagonal column to the pair. For T the analogous largest gain in row zero is 5, strictly below the gain in row two from switching its diagonal column to the pair.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

theorem subsidy_own_marginal_gap :
    let V : Fin 3 → Fin 16 → ℕ :=
      ![![0,14,6,14,10,15,14,21,8,14,14,21,21,21,21,21],
        ![0,10,14,15,6,14,14,21,8,21,14,21,14,21,21,21],
        ![0,6,10,14,14,14,15,21,8,14,21,21,14,21,21,21]]
    let U : Fin 3 → Fin 3 → ℕ := fun i => ![V i 9, V i 2, V i 4]
    let T : Fin 3 → Fin 3 → ℕ := fun i => ![V i 5, V i 2, V i 8]
    let unique := fun (M : Fin 3 → Fin 3 → ℕ) (w : ℕ) =>
      M 0 0 + M 1 1 + M 2 2 = w ∧
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        (i ≠ 0 ∨ j ≠ 1 ∨ k ≠ 2) → M 0 i + M 1 j + M 2 k < w
    let m := fun (p x y : Fin 16) => V 0 p - min (V 0 x) (V 0 y)
    (∀ i, V i 0 = 0) ∧
    (∀ (i : Fin 3) (s : Fin 16) (g : Fin 4), s.val / 2 ^ g.val % 2 = 0 →
      let t : Fin 16 := ⟨(s.val + 2 ^ g.val) % 16, Nat.mod_lt _ (by decide)⟩
      V i s ≤ V i t ∧ V i t ≤ V i s + 14 ∧
        (s ≠ 0 → 14 ≤ V i t ∧ V i t ≤ V i s + 13)) ∧
    unique U 42 ∧ unique T 37 ∧
    m 9 1 8 = 6 ∧ U 1 1 + m 9 1 8 < U 1 0 ∧
    m 5 1 4 = 5 ∧ T 2 2 + m 5 1 4 < T 2 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide
  · decide
  · decide
  · decide
