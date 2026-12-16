import AFTD.Prelude
import AFTD.Kb.Tcs.IntegerLatticeGraph

/-!
# integer_lattice_linear_kernel_isIndepSet

Topic: graphs   Node: 9bd6e0415b0f

Provenance: helper lemma. arXiv:2612.19418 Theorem 4 proof

For any modulus $q \ge 2$ and integer weights $a_i$ not divisible by $q$, the set of lattice points satisfying $\sum_{i} a_i x_i \equiv 0 \pmod q$ is an independent set in the integer lattice graph.
-/

/-- The kernel of a linear form modulo q with non-multiple coefficients is an independent set. -/
theorem integer_lattice_linear_kernel_isIndepSet (m : ℕ) (q : ℤ) (hq : 2 ≤ q)
    (a : Fin m → ℤ) (ha : ∀ i : Fin m, ¬ (q ∣ a i)) :
    (integer_lattice_graph m).IsIndepSet {x : Fin m → ℤ | q ∣ ∑ i : Fin m, a i * x i} := by
  have _ := hq
  intro x (hx : q ∣ ∑ i, a i * x i) y (hy : q ∣ ∑ i, a i * y i) _ hadj
  simp only [integer_lattice_graph] at hadj
  rcases hadj with ⟨i, hi_diff, hi_eq⟩
  have hsub : q ∣ (∑ j : Fin m, a j * x j) - (∑ j : Fin m, a j * y j) := dvd_sub hx hy
  rw [← Finset.sum_sub_distrib] at hsub
  have hterm : ∀ j : Fin m, a j * x j - a j * y j = if j = i then a i * (x i - y i) else 0 := by
    intro j
    split_ifs with hj
    · subst hj; ring
    · rw [hi_eq j hj]
      ring
  have hsum : (∑ j : Fin m, (a j * x j - a j * y j)) = a i * (x i - y i) := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum] at hsub
  apply ha i
  rcases hi_diff with h1 | h2
  · rw [h1] at hsub
    simpa using hsub
  · rw [h2] at hsub
    have : q ∣ - (a i * -1) := dvd_neg.mpr hsub
    ring_nf at this
    exact this
