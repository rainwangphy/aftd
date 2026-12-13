import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe

/-!
# qubit_compression_loss_diagonal_family_attains

Topic: quantum   Node: 09857a965dde

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit), Proposition 3 shows the diagonal algebra has no rank-two scalar compression. Together with qubit_compression_loss_diagonal_family_ge this gives the exact least loss 2/n of every orthonormal basis of the traceless real diagonal matrices, the extremal value conjectured in OP-3544.

For every natural number n ≥ 2 and every d : Fin (n − 1) → Fin n → ℝ with ∑_a d j a = 0 for every j and ∑_a d i a * d j a = 1 if i = j and 0 otherwise (for all i, j), there exists Q : Matrix (Fin n) (Fin 2) ℂ with Qᴴ * Q = 1 and qubit_compression_loss A Q = 2 / n, where A j is the diagonal matrix Matrix.diagonal (fun a => (d j a : ℂ)).
-/

theorem in1920d_attain (m : ℕ) (hm : 1 ≤ m) (d : Fin m → Fin (m + 1) → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      qubit_compression_loss (fun j => Matrix.diagonal fun a => (d j a : ℂ)) Q = 2 / (((m + 1 : ℕ) : ℝ)) := by
  have hζ := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  have hsum : ∑ a : Fin (m + 1), (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))) ^ (a : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))) ^ i)]
    exact hζ.geom_sum_eq_zero (by omega)
  have hnorm : ∀ a : ℕ, Complex.normSq ((Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))) ^ a) = 1 := by
    intro a
    rw [Complex.normSq_eq_norm_sq, norm_pow, hζ.norm'_eq_one (by omega)]; simp
  generalize Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) = ζ at hsum hnorm
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsq := Real.mul_self_sqrt hpos.le
  have hs0 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ * ((m + 1 : ℕ) : ℝ) = 1 := by
    nth_rewrite 3 [← hsq]
    field_simp
  generalize (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ = s at hs2
  have hs2c : (s : ℂ) * s * ((m + 1 : ℕ) : ℂ) = 1 := by exact_mod_cast hs2
  have hconj : ∀ a : ℕ, (starRingEnd ℂ) (ζ ^ a) * ζ ^ a = 1 := by
    intro a
    rw [← Complex.normSq_eq_conj_mul_self, hnorm a]; simp
  have hsumc : ∑ a : Fin (m + 1), (starRingEnd ℂ) (ζ ^ (a : ℕ)) = 0 := by
    rw [← map_sum, hsum]; simp
  have hsumc' : ∑ a : Fin (m + 1), (starRingEnd ℂ) ζ ^ (a : ℕ) = 0 := by simpa [map_pow] using hsumc
  have hQ : (Matrix.of fun (a : Fin (m + 1)) (k : Fin 2) => if k = 0 then (s : ℂ) else (s : ℂ) * ζ ^ (a : ℕ)).conjTranspose *
      (Matrix.of fun (a : Fin (m + 1)) (k : Fin 2) => if k = 0 then (s : ℂ) else (s : ℂ) * ζ ^ (a : ℕ)) = 1 := by
    ext k l
    fin_cases k <;> fin_cases l
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      push_cast at hs2c
      linear_combination hs2c
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.mul_sum, hsum]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.sum_mul, ← Finset.mul_sum, hsumc']
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      simp
      have h6 : ∀ x : Fin (m + 1), (s : ℂ) * (starRingEnd ℂ) ζ ^ (x : ℕ) * ((s : ℂ) * ζ ^ (x : ℕ)) = (s : ℂ) * s := by
        intro x
        have := hconj x
        rw [map_pow] at this
        linear_combination (s : ℂ) * s * this
      rw [Finset.sum_congr rfl fun x _ => h6 x]
      simp
      push_cast at hs2c
      linear_combination hs2c
  refine ⟨_, hQ, ?_⟩
  rw [in1920_diag_core m d h0 horth _ hQ]
  simp [Complex.normSq_mul, hnorm]
  push_cast at hs2
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e : s * s = 1 / ((m : ℝ) + 1) := by
    rw [eq_div_iff hN.ne']; linarith
  rw [e]
  field_simp
  ring

theorem qubit_compression_loss_diagonal_family_attains (n : ℕ) (hn : 2 ≤ n)
    (d : Fin (n - 1) → Fin n → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      qubit_compression_loss (fun j => Matrix.diagonal fun a => (d j a : ℂ)) Q = 2 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact in1920d_attain m (by omega) d h0 horth
