import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# cradle_disorder_expected_squared_error

Topic: classical_mechanics   Node: 3387804a2c55

Provenance: formalization of a published result. Source: knowledgebase OP-4078; arXiv:2008.01685

For parameters a, b, θ, U : ℝ and n : ℕ, the expected squared uniform error cradle_disorder_expected_squared_error is the average over all σ, τ : Fin n → Bool (divided by 2^(2n)) of the supremum over u : ℝ with |u| ≤ U of (V_n(π + u / √n) - Q^(-1/2) * Real.exp(-(u - D_n)^2 / (4 * Q)))^2, where h = if θ = 0 then 0 else Nat.floor ((n : ℝ) ^ θ), Q = 1 + (1 - θ) * b^2, m : Fin (n + 1) → ℝ has m i = Nat.centralBinom i.val * Nat.centralBinom (n - i.val) * (1 + (a * (if σ ⟨i.val, _⟩ then 1 else -1) + b * (if τ ⟨i.val, _⟩ then 1 else -1)) / Real.sqrt (Real.log n)) for h ≤ i.val ∧ i.val + 1 + h ≤ n and unchanged otherwise, k : Fin n → ℝ has k i = (Nat.centralBinom i.val * Nat.centralBinom (n - i.val) * (2 * i.val + 1) * (n - i.val) / 2) / (1 + (a * (if σ i then 1 else -1) - b * (if τ i then 1 else -1)) / Real.sqrt (Real.log n)) for h ≤ i.val ∧ i.val + 1 + h ≤ n and unchanged otherwise, D_n = a * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n), (if σ i then 1 else -1) * Real.sqrt (n / ((i.val + 1) * (n - i.val) * Real.log n)), G = Matrix.fromBlocks 0 1 (- (Matrix.diagonal m)⁻¹ * spring_chain_stiffness k) 0, and V_n t = (NormedSpace.exp (t • G)) (Sum.inr (Fin.last n)) (Sum.inr 0).
-/

open BigOperators in
/-- Mean squared uniform error of the transmitted pulse under logarithmic disorder on [-U, U]. -/
noncomputable def cradle_disorder_expected_squared_error (a b θ U : ℝ) (n : ℕ) : ℝ :=
  let h := if θ = 0 then 0 else Nat.floor ((n : ℝ) ^ θ)
  let Q := 1 + (1 - θ) * b ^ 2
  let err_sample := fun (σ τ : Fin n → Bool) =>
    let m := fun (i : Fin (n + 1)) =>
      let m0 := (Nat.centralBinom i.val * Nat.centralBinom (n - i.val) : ℝ)
      if hcond : h ≤ i.val ∧ i.val + 1 + h ≤ n then
        have hi : i.val < n := by omega
        let s := if σ ⟨i.val, hi⟩ then (1 : ℝ) else -1
        let t := if τ ⟨i.val, hi⟩ then (1 : ℝ) else -1
        m0 * (1 + (a * s + b * t) / Real.sqrt (Real.log (n : ℝ)))
      else m0
    let k := fun (i : Fin n) =>
      let k0 := (Nat.centralBinom i.val * Nat.centralBinom (n - i.val) : ℝ) * (2 * (i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / 2
      if h ≤ i.val ∧ i.val + 1 + h ≤ n then
        let s := if σ i then (1 : ℝ) else -1
        let t := if τ i then (1 : ℝ) else -1
        k0 / (1 + (a * s - b * t) / Real.sqrt (Real.log (n : ℝ)))
      else k0
    let Dn := a * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n),
      (if σ i then (1 : ℝ) else -1) *
        Real.sqrt ((n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ)))
    let G : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ :=
      Matrix.fromBlocks 0 1 (- (Matrix.diagonal m)⁻¹ * spring_chain_stiffness k) 0
    let Vn := fun (t : ℝ) => (NormedSpace.exp (t • G)) (Sum.inr (Fin.last n)) (Sum.inr 0)
    ⨆ (u : ℝ) (_ : |u| ≤ U),
      (Vn (Real.pi + u / Real.sqrt (n : ℝ)) -
        Q ^ (-(1 / 2 : ℝ)) * Real.exp (- (u - Dn) ^ 2 / (4 * Q))) ^ 2
  (∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool, err_sample σ τ) / (2 : ℝ) ^ (2 * n)
