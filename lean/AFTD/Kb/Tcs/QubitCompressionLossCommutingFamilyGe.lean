import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Physics.IsSymmetric
import AFTD.Kb.Tcs.C

/-!
# qubit_compression_loss_commuting_family_ge

Topic: quantum   Node: 28ce27f7cd86

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit), Proposition 3 shows the diagonal algebra has no rank-two scalar compression. OP-3544 conjectures that the least loss of n − 1 orthonormal traceless Hermitian operators equals 2/n exactly when they commute; this proves the 'if' half: every commuting family has loss at least 2/n at every frame.

For every natural number n ≥ 2, every family A : Fin (n − 1) → Matrix (Fin n) (Fin n) ℂ such that every A j is Hermitian, every A j has trace 0, trace(A i * A j) = 1 if i = j and 0 otherwise (for all i, j), and A i * A j = A j * A i for all i, j, and every Q : Matrix (Fin n) (Fin 2) ℂ with Qᴴ * Q = 1, one has 2 / n ≤ qubit_compression_loss A Q.
-/

theorem in1920c_simdiag {m : ℕ} (n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (hC : ∀ i j, A i * A j = A j * A i) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 ∧
      ∀ j, ∃ d : Fin n → ℂ, U.conjTranspose * A j * U = Matrix.diagonal d := by
  classical
  let T : Fin m → Module.End ℂ (EuclideanSpace ℂ (Fin n)) := fun j => Matrix.toEuclideanLin (A j)
  have hT : ∀ j, (T j).IsSymmetric := fun j => Matrix.isHermitian_iff_isSymmetric.mp (hH j)
  have hTC : Pairwise (Function.onFun Commute T) := by
    intro i j _
    show T i * T j = T j * T i
    ext v : 1
    apply WithLp.ofLp_injective
    simp [T, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec, hC i j]
  have hV0' := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hTC
  have hfin : Set.Finite {χ : Fin m → ℂ | (⨅ j, Module.End.eigenspace (T j) (χ j)) ≠ ⊥} :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hV0'.independent
  haveI : Finite {χ : Fin m → ℂ // (⨅ j, Module.End.eigenspace (T j) (χ j)) ≠ ⊥} := hfin.to_subtype
  haveI := Fintype.ofFinite {χ : Fin m → ℂ // (⨅ j, Module.End.eigenspace (T j) (χ j)) ≠ ⊥}
  have hV' : OrthogonalFamily ℂ
      (fun χ : {χ : Fin m → ℂ // (⨅ j, Module.End.eigenspace (T j) (χ j)) ≠ ⊥} =>
        ((⨅ j, Module.End.eigenspace (T j) (χ.1 j) : Submodule ℂ (EuclideanSpace ℂ (Fin n)))))
      fun χ => (⨅ j, Module.End.eigenspace (T j) (χ.1 j)).subtypeₗᵢ :=
    hV0'.comp Subtype.val_injective
  have hV : DirectSum.IsInternal
      (fun χ : {χ : Fin m → ℂ // (⨅ j, Module.End.eigenspace (T j) (χ j)) ≠ ⊥} =>
        ((⨅ j, Module.End.eigenspace (T j) (χ.1 j) : Submodule ℂ (EuclideanSpace ℂ (Fin n))))) := by
    rw [hV'.isInternal_iff]
    rw [iSup_ne_bot_subtype (fun χ : Fin m → ℂ => (⨅ j, Module.End.eigenspace (T j) (χ j) : Submodule ℂ (EuclideanSpace ℂ (Fin n)))), htop,
      Submodule.top_orthogonal_eq_bot]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hb : ∀ a j, T j (hV.subordinateOrthonormalBasis hn hV' a)
      = (hV.subordinateOrthonormalBasisIndex hn a hV').1 j • (hV.subordinateOrthonormalBasis hn hV' a) := by
    intro a j
    have := hV.subordinateOrthonormalBasis_subordinate hn a hV'
    rw [Submodule.mem_iInf] at this
    exact Module.End.mem_eigenspace_iff.mp (this j)
  have ho := orthonormal_iff_ite.mp (hV.subordinateOrthonormalBasis hn hV').orthonormal
  generalize hV.subordinateOrthonormalBasis hn hV' = b at hb ho
  generalize hV.subordinateOrthonormalBasisIndex hn = α at hb
  have ho' : ∀ a c, ∑ i, star (b a i) * b c i = if a = c then 1 else 0 := by
    intro a c
    rw [← ho a c, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hb' : ∀ c j i, ∑ k, A j i k * b c k = (α c hV').1 j * b c i := by
    intro c j i
    have := congrFun (congrArg WithLp.ofLp (hb c j)) i
    simpa [T, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct] using this
  refine ⟨Matrix.of fun i a => b a i, ?_, fun j => ⟨fun a => (α a hV').1 j, ?_⟩⟩
  · ext a c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact ho' a c
  · ext a c
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply, hb']
    have h5 : ∑ i, star (b a i) * ((α c hV').1 j * b c i) = (α c hV').1 j * ∑ i, star (b a i) * b c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h5, ho' a c]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]

theorem qubit_compression_loss_commuting_family_ge (n : ℕ) (hn : 2 ≤ n)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (htr : ∀ j, (A j).trace = 0) (horth : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hcomm : ∀ i j, A i * A j = A j * A i)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    2 / (n : ℝ) ≤ qubit_compression_loss A Q := by
  obtain ⟨U, hU, hdiag⟩ := in1920c_simdiag n A hH hcomm
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  choose d hd using hdiag
  -- the diagonal entries are real
  have hreal : ∀ j a, (d j a).im = 0 := by
    intro j a
    have hB : (U.conjTranspose * A j * U).IsHermitian := by
      have := hH j
      unfold Matrix.IsHermitian at this ⊢
      simp [Matrix.conjTranspose_mul, this, Matrix.mul_assoc]
    have h := hB.apply a a
    rw [hd j] at h
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have hdr : ∀ j, U.conjTranspose * A j * U = Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ) := by
    intro j
    rw [hd j]
    congr 1
    funext a
    exact Complex.ext (by simp) (by simp [hreal j a])
  have hAj : ∀ j, A j = U * (Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ)) * U.conjTranspose := by
    intro j
    rw [← hdr j]
    calc A j = (U * U.conjTranspose) * A j * (U * U.conjTranspose) := by rw [hU']; simp
      _ = U * (U.conjTranspose * A j * U) * U.conjTranspose := by simp only [Matrix.mul_assoc]
  have h0 : ∀ j, ∑ a, (d j a).re = 0 := by
    intro j
    have h := htr j
    rw [hAj j, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal] at h
    exact_mod_cast h
  have h1 : ∀ i j, ∑ a, (d i a).re * (d j a).re = if i = j then 1 else 0 := by
    intro i j
    have h := horth i j
    rw [hAj i, hAj j] at h
    have e : U * (Matrix.diagonal fun a => (((d i a).re : ℝ) : ℂ)) * U.conjTranspose *
        (U * (Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ)) * U.conjTranspose)
        = U * ((Matrix.diagonal fun a => (((d i a).re : ℝ) : ℂ)) * (Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ))) * U.conjTranspose := by
      calc _ = U * (Matrix.diagonal fun a => (((d i a).re : ℝ) : ℂ)) * (U.conjTranspose * U) *
            (Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ)) * U.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at h
    have h' : ((∑ a, (d i a).re * (d j a).re : ℝ) : ℂ) = ((if i = j then 1 else 0 : ℝ) : ℂ) := by
      push_cast; rw [h]; split_ifs <;> simp
    exact_mod_cast h'
  have hQ' : (U.conjTranspose * Q).conjTranspose * (U.conjTranspose * Q) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul, hQ]
  have key := qubit_compression_loss_diagonal_family_ge n hn (fun j a => (d j a).re) h0 h1 (U.conjTranspose * Q) hQ'
  have e2 : qubit_compression_loss (fun j => Matrix.diagonal fun a => (((d j a).re : ℝ) : ℂ)) (U.conjTranspose * Q)
      = qubit_compression_loss A Q := by
    have := qubit_compression_loss_unitary_conj A U (U.conjTranspose * Q)
    rw [← Matrix.mul_assoc, hU', Matrix.one_mul] at this
    rw [← this]
    congr 1
    funext j
    exact (hdr j).symm
  rw [← e2]; exact key
