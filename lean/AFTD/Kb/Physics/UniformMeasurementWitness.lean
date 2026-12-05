import AFTD.Prelude

/-!
# uniform_measurement_witness

Topic: quantum_mechanics   Node: 126f07e3ea55

Provenance: formalization of a published result. Source: arXiv:2508.09259, Sec. III

The real matrix uniform_measurement_witness n w : Matrix (Fin n → Bool) (Fin n → Bool) ℝ, parametrized by real outcome weights w : Fin 4 → (Fin n → Bool) → ℝ, whose (x, y) entry is the sum over a : Fin 4 and b : Fin n → Bool of w a b * basisAmp a b x * basisAmp a b y, where basisAmp is the product over qubits i : Fin n of single-qubit measurement amplitudes at x-z rotation angles 0, π/4, π/8, and -π/8.
-/

/-- Real symmetric matrix W formed by a linear statistic of four global measurement bases. -/
noncomputable def uniform_measurement_witness (n : ℕ)
    (w : Fin 4 → (Fin n → Bool) → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  let angle : Fin 4 → ℝ
    | 0 => 0
    | 1 => Real.pi / 4
    | 2 => Real.pi / 8
    | 3 => -Real.pi / 8
  let singleAmp (θ : ℝ) (x b : Bool) : ℝ :=
    match b, x with
    | false, false => Real.cos θ
    | false, true  => Real.sin θ
    | true,  false => -Real.sin θ
    | true,  true  => Real.cos θ
  let basisAmp (a : Fin 4) (b x : Fin n → Bool) : ℝ :=
    ∏ i : Fin n, singleAmp (angle a) (x i) (b i)
  fun x y => ∑ a : Fin 4, ∑ b : Fin n → Bool,
    w a b * basisAmp a b x * basisAmp a b y
