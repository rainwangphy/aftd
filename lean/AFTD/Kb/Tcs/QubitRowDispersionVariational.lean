import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitPolarRowImbalanceLeDispersion

/-!
# qubit_row_dispersion_variational

Topic: quantum   Node: ddc74d89c8d3

Provenance: helper lemma. OP-3544. Helper for qubit_minimum_diagonal_row_dispersion. Reuse the two Gram matrices in qubit_polar_row_imbalance_le_dispersion. Experiment 73442 tests a rank-two choice of the free matrices.

For each i, stack row i of the n−1 input matrices with entry i erased to get B, and put T = n B Bᴴ. Row dispersion is the attained maximum, over an independent complex (n−1) by (n−1) matrix Z for each i, of the sum over i of the real traces of (I−T)Z + Zᴴ(I−T) − Zᴴ(I+T)Z.
-/

open Matrix Complex Finset QPolarRow in
open scoped MatrixOrder ComplexOrder in
theorem qubit_row_dispersion_variational {n : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest (Set.range fun Z : Fin n → Matrix (Fin (n-1)) (Fin (n-1)) ℂ =>
      ∑ i : Fin n,
        let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun j k => QFlat.off (A j) i k
        let T := (n:ℂ) • (B * Bᴴ)
        ((1-T)*Z i + (Z i)ᴴ*(1-T) - (Z i)ᴴ*(1+T)*Z i).trace.re)
      (qubit_row_dispersion A) := by
  let B (i : Fin n) : Matrix (Fin (n-1)) (Fin n) ℂ :=
    Matrix.of fun j k => QFlat.off (A j) i k
  let T (i : Fin n) := (n:ℂ) • (B i * (B i)ᴴ)
  let L (i : Fin n) := (1+T i)⁻¹ * (1-T i)
  have ht (i) : (T i).PosSemidef :=
    (posSemidef_self_mul_conjTranspose (B i)).smul (by positivity : (0:ℂ) ≤ n)
  have leq (i) : (1+T i)*L i=1-T i := QPolarRow.solve (ht i) _
  have mass : qubit_row_dispersion A = ∑ i, ((1-T i)*L i).trace.re := by
    unfold qubit_row_dispersion
    apply Finset.sum_congr rfl
    intro i _
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1
    let W := P + (n:ℂ) • ((B i)ᴴ * B i)
    let H := (1+W)⁻¹ * (1-W)
    have hb : ∀ a, B i a i = 0 := by simp [B,QFlat.off]
    obtain ⟨tr,hw,ph⟩ := QPolarRow.transfer i hb
    change W.PosSemidef at hw
    change ((1-W)*H).trace = ((1-T i)*L i).trace at tr
    change P*H=0 at ph
    have he : (1+W)*H=1-W := QPolarRow.solve hw _
    have rowzero (j) : H i j=0 := by
      simpa only [P,Matrix.single_mul_apply_same,one_mul,Matrix.zero_apply]
        using congrArg (fun M => M i j) ph
    have ec : (1-W)*H = Hᴴ * H + (n:ℂ) • ((B i*H)ᴴ*(B i*H)) := by
      rw [← QPolarRow.cost hw he,Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,
        show W*H=(n:ℂ) • ((B i)ᴴ*(B i*H)) by
          rw [show W=P+(n:ℂ) • ((B i)ᴴ*B i) from rfl,Matrix.add_mul,ph,zero_add,
            Matrix.smul_mul,Matrix.mul_assoc],
        Matrix.mul_add,Matrix.mul_smul,Matrix.conjTranspose_mul (B i) H,Matrix.mul_assoc Hᴴ (B i)ᴴ]
    change (∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, normSq ((B i * H) j l)) = _
    rw [← tr,ec,trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,QPolarRow.frob,QPolarRow.frob]
    simp [rowzero]
  rw [mass]
  constructor
  · refine ⟨L, Finset.sum_congr rfl fun i _ => ?_⟩
    change ((1-T i)*L i+(L i)ᴴ*(1-T i)-(L i)ᴴ*(1+T i)*L i).trace.re = _
    rw [Matrix.mul_assoc (L i)ᴴ (1+T i),leq,add_sub_cancel_right]
  · rintro _ ⟨Z,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    have h := (Complex.nonneg_iff.mp
      (((PosDef.one.add_posSemidef (ht i)).posSemidef.conjTranspose_mul_mul_same
        (L i-Z i)).trace_nonneg)).1
    have e : (L i)ᴴ*(1+T i)=1-T i := by
      have f := congrArg Matrix.conjTranspose (leq i)
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one,(ht i).isHermitian.eq] at f
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,e,
      Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc (Z i)ᴴ (1+T i) (L i),leq] at h
    change ((1-T i)*Z i+(Z i)ᴴ*(1-T i)-(Z i)ᴴ*(1+T i)*Z i).trace.re ≤ _
    simp only [trace_sub,trace_add,Complex.sub_re,Complex.add_re] at h ⊢
    linarith
