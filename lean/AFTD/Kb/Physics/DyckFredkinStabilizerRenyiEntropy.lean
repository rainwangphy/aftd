import AFTD.Prelude
import AFTD.Kb.Tcs.PauliString
import AFTD.Kb.Tcs.Hn
import AFTD.Kb.Tcs.InstFintypePauliString
import AFTD.Kb.Tcs.PauliOp

/-!
# dyckFredkinStabilizerRenyiEntropy

Topic: quantum_mechanics   Node: 54c480165272

Provenance: formalization of a published result. Source: arXiv:2609.09545, Eqs. (2.1), (2.14)

The stabilizer Rényi-a entropy `dyckFredkinStabilizerRenyiEntropy n h a : ℝ` of the tilted Dyck-Fredkin ground state on `2 * n` qubits with deformation tilt parameter `h : ℝ` and Rényi parameter `a : ℕ`, defined as `Real.logb 2 (2^(-(2*n : ℝ)) * pauliSum) / (1 - (a : ℝ))`, where `pauliSum = ∑ P : PauliString (2 * n), ‖inner ℂ ψ ((pauliOp P) ψ)‖ ^ (2 * a)` and `ψ : Hn (2 * n)` is the normalized ground state with amplitudes `Real.exp (h * area p / 2)` on computational basis states `toBits p` for Dyck words `p : { p : DyckWord // p.semilength = n }`.
-/

/-- The stabilizer Rényi entropy of the tilted Dyck-Fredkin ground state on 2n qubits. -/
noncomputable def dyckFredkinStabilizerRenyiEntropy (n : ℕ) (h : ℝ) (a : ℕ) : ℝ :=
  let area (p : DyckWord) : ℕ :=
    ∑ i ∈ Finset.range p.toList.length,
      ((p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D)
  let toBits (p : { p : DyckWord // p.semilength = n }) : Fin (2 * n) → Fin 2 := fun i =>
    have hlen : i.1 < p.1.toList.length := by
      rw [← p.1.two_mul_semilength_eq_length, p.2]
      exact i.2
    match p.1.toList.get ⟨i.1, hlen⟩ with
    | DyckStep.U => 0
    | DyckStep.D => 1
  let Z : ℝ := ∑ p : { p : DyckWord // p.semilength = n }, Real.exp (h * (area p.1 : ℝ))
  let ψ : Hn (2 * n) := (1 / Real.sqrt Z : ℂ) • ∑ p : { p : DyckWord // p.semilength = n },
    EuclideanSpace.single (toBits p) ((Real.exp (h * (area p.1 : ℝ) / 2) : ℝ) : ℂ)
  let pauliSum : ℝ := ∑ P : PauliString (2 * n), ‖inner ℂ ψ ((pauliOp P) ψ)‖ ^ (2 * a)
  let N : ℝ := 2 * n
  Real.logb 2 ((2 : ℝ) ^ (-N) * pauliSum) / (1 - (a : ℝ))
