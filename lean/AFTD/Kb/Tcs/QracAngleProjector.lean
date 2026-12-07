import AFTD.Prelude
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracParityOperator

/-!
# qrac_angle_projector

Topic: quantum   Node: b6b591477bc2

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1, Eq. (247), (249), (251): P_theta = (1/4)(I + Q_1)(I + Q_2) with Q_1 = L_1, Q_2 = i L_2 C

With n : ℕ and θ : Fin n → ℝ, in this order, qrac_angle_projector n θ is the complex matrix indexed by (Fin n → Bool) × (Fin n → Bool) given by (1/4 : ℂ) • ((1 + L1) * (1 + Complex.I • (L2 * qrac_parity_operator n))), where L1 = ∑ i : Fin n, c_i • qrac_clifford_generator n i with c_i the complex cast of the real number Real.sqrt (2/n) * Real.cos (θ i), and L2 = ∑ i : Fin n, s_i • qrac_clifford_generator n i with s_i the complex cast of the real number Real.sqrt (2/n) * Real.sin (θ i). Here 1 is the identity matrix, * is the matrix product, and the order of the factors is exactly as written: first (1 + L1), then (1 + i • (L2 * C)) with C = qrac_parity_operator n on the right of L2. When θ is an angle configuration this is the orthogonal projector onto the common +1 eigenspace of Q_1 = L1 and Q_2 = i L2 C.
-/

noncomputable def qrac_angle_projector (n : ℕ) (θ : Fin n → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1/4 : ℂ) • ((1 + ∑ i : Fin n, ((Real.sqrt (2/(n:ℝ)) * Real.cos (θ i) : ℝ) : ℂ) • qrac_clifford_generator n i) * (1 + Complex.I • ((∑ i : Fin n, ((Real.sqrt (2/(n:ℝ)) * Real.sin (θ i) : ℝ) : ℂ) • qrac_clifford_generator n i) * qrac_parity_operator n)))
