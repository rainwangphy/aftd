import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedSplit
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseTraceIdentity
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatTransverseProjectionNecessary

/-!
# flat_transverse_projection_window

Topic: quantum   Node: 4ce1094c1b47

Provenance: original. Related work: OP-4076. Theorem 2 of arXiv:2610.36076 treats fixed Pauli supports. The earlier compression result for general probes assumes symmetric projected products and a bound on all Hermitian families.

Let A be a flat family of m traceless trace-orthonormal Hermitian r by r matrices with constant c, where r>0, cr>1 and (cr+1)²=r. Write P for trace projection onto A and use the Hilbert–Schmidt norm. For a real a, let the test at a mean that 4(1+2/r)(rc²+3c−1) ‖PX‖² ≤ a∑ᵢ ‖P(AᵢX+XAᵢ)‖² for every traceless Hermitian X. The gap means that for every B satisfying flat_transverse_pair A B c we have 2c∑ᵢ Re Tr(BᵢBᵢ) ≤ 4 flat_transverse_energy A B. Suppose s>0 and 2c+2s<1. Assume ∑ᵢⱼ Re Tr(CⱼP(AⱼAᵢ)Cᵢ) ≥ (c−s²)∑ᵢ ‖Cᵢ‖² for each family of traceless Hermitian matrices C with ∑ᵢ AᵢCᵢ=0. Then the gap implies the test at 2−2c+2s+2/r. Conversely the test at 2−2c−2s implies the gap with equality precisely for Bᵢ=AᵢX+XAᵢ where X is a common traceless Hermitian matrix trace-orthogonal to all Aᵢ and AᵢAⱼ+AⱼAᵢ.
-/

open scoped Matrix Kronecker
open Matrix Finset QUniform FlatAction FlatResidual

open ProjectionGap in
theorem flat_transverse_projection_window {r m : ℕ} {A : Fam r m} {c s : ℝ}
    (hr : 0 < (r:ℝ)) (htc : 1 < c*r) (hsq : (c*r+1)^2=r)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : 0 < s) (hsmall : 2*c+2*s<1)
    (hk : ∀ C : Fam r m, (∀ i, (C i).IsHermitian) → (∀ i, (C i).trace=0) →
      contract A C=0 → (c-s^2)*FlatResidual.cost C ≤ dotR C (block A C)) :
    let test := fun a : ℝ => ∀ X : Mat r, X.IsHermitian → X.trace=0 →
      4*(1+2/(r:ℝ))*(r*c^2+3*c-1)*energy (part A X) ≤
        a*(∑ i, energy (part A (A i*X + X*A i)))
    ((∀ B : Fam r m, flat_transverse_pair A B c →
      2*c*(∑ i, (B i*B i).trace.re) ≤ 4*flat_transverse_energy A B) →
        test (2-2*c+2*s+2/r)) ∧
    (test (2-2*c-2*s) →
      ∀ B : Fam r m, flat_transverse_pair A B c →
      2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
      (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
        ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
          (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
          ∀ i, B i = A i * X + X * A i)) := by
  intro test
  have g : penalty c r = 4*(1+2/(r:ℝ))*(r*c^2+3*c-1) := by
    unfold penalty
    rw [(FlatResidual.params hr htc hsq).2.2.2]
    ring
  constructor
  · intro good X hx hx0
    rw [← g,← explicit A ht X]
    refine necessary hr htc hsq h ha ht hg (by linarith) ?_ good hx hx0
    exact fun C hc hc0 hz => (both hs h ha hg hc hz (hk C hc hc0 hz)).2
  · intro hm B hb
    refine sufficient hr htc hsq (show 1<2-2*c-2*s by linarith) ?_ ?_ hb
    · exact fun C hc hc0 hz => (both hs h ha hg hc hz (hk C hc hc0 hz)).1
    · intro X hx hx0
      rw [explicit A ht,g]
      exact hm X hx hx0
