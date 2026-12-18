import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# qubit_polar_row_imbalance_le_dispersion

Topic: quantum   Node: 6ebd0d2d1d54

Provenance: helper lemma. OP-3544, studying possible obstructions to the critical loss bound motivated by arXiv:2612.14414 Eq. (3). IN-2187. Polar factor comparison for the weighted row dispersion, experiments 65788 and 65790.

For any natural n and any n−1 complex n by n matrices, let B_i be the matrix whose rows are row i of each input with entry i set to zero. For each i take the positive square root of n B_i B_iᴴ. The sum of the squares of the imaginary parts of all entries of these square roots over all i is at most qubit_row_dispersion of the family.
-/

namespace QPolarRow
open Matrix Complex Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n m : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

lemma left {W : Sq} (hw : W.PosSemidef) :
    (1+W)*(1+W)⁻¹ = 1 ∧ (1+W)⁻¹*(1+W) = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (PosDef.one.add_posSemidef hw).isUnit
  exact ⟨mul_nonsing_inv _ hu,nonsing_inv_mul _ hu⟩

lemma solve {W : Sq} (hw : W.PosSemidef) (X : Sq) :
    (1+W)*((1+W)⁻¹ * X) = X := by
  rw [← Matrix.mul_assoc,(left hw).1, Matrix.one_mul]

lemma frob (X : Matrix (Fin m) (Fin n) ℂ) :
    (Xᴴ * X).trace.re = ∑ i, ∑ j, normSq (X i j) := by
  rw [trace_mul_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.mul_conj]

lemma cost {W : Sq} (hw : W.PosSemidef) {Z : Sq} (hz : (1+W)*Z = 1-W) :
    Zᴴ * (1+W) * Z = (1-W) * Z := by
  have e := congrArg Matrix.conjTranspose hz
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,hw.isHermitian.eq] at e
  rw [e]

lemma sqrt_cost {T : Sq} (ht : T.PosSemidef) {L : Sq} (hl : (1+T)*L = 1-T) :
    ∑ a, ∑ b, ((CFC.sqrt T) a b).im ^ 2 ≤ ((1-T)*L).trace.re := by
  let C := CFC.sqrt T
  have hc : C.PosSemidef := (CFC.sqrt_nonneg T).posSemidef
  have sq : C*C=T := CFC.sqrt_mul_sqrt_self _ ht.nonneg
  let U := (1+T)⁻¹ * (1-C)
  have hu : (1+T)*U=1-C := solve ht _
  have hu' : (1+C)*U=L := by
    have e : (1+T)*((1+C)*U)=(1+T)*L := by
      rw [hl,← Matrix.mul_assoc,show (1+T)*(1+C)=(1+C)*(1+T) by rw [← sq]; noncomm_ring,
        Matrix.mul_assoc,hu,← sq]
      noncomm_ring
    have g := congrArg (fun A => (1+T)⁻¹*A) e
    simpa only [← Matrix.mul_assoc,(left ht).2,Matrix.one_mul] using g
  have d : (1-T)*L - (1-C)ᴴ*(1-C) = Uᴴ * (C + Cᴴ*C*C) * U + Uᴴ * (C + Cᴴ*C*C) * U := by
    rw [← cost ht hl,← hu',← hu]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hc.isHermitian.eq,ht.isHermitian.eq]
    rw [← sq]
    noncomm_ring
  have nn : 0 ≤ (Uᴴ * (C + Cᴴ*C*C) * U).trace.re :=
    (Complex.nonneg_iff.mp ((hc.add (hc.conjTranspose_mul_mul_same C)).conjTranspose_mul_mul_same U).trace_nonneg).1
  have e := congrArg (fun A => (Matrix.trace A).re) d
  simp only [trace_sub, trace_add, sub_re, add_re, frob] at e
  refine le_trans ?_ (show ∑ a, ∑ b, normSq ((1-C) a b) ≤ ((1-T)*L).trace.re by linarith)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  change (C i j).im ^ 2 ≤ _
  simp only [Matrix.sub_apply, Matrix.one_apply, Complex.normSq_apply]
  split <;> simp <;> nlinarith [sq_nonneg (C i j).re, sq_nonneg (1-(C i j).re)]

lemma transfer {B : Matrix (Fin (n-1)) (Fin n) ℂ} (i : Fin n) (hb : ∀ a, B a i = 0) :
    let W : Sq := Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    let T := (n:ℂ) • (B*Bᴴ)
    let L := (1+T)⁻¹ * (1-T)
    ((1-W)*H).trace = ((1-T)*L).trace ∧ W.PosSemidef ∧ Matrix.single i i (1:ℂ) * H = 0 := by
  let P : Sq := Matrix.single i i (1:ℂ)
  let W : Sq := P + (n:ℂ) • (Bᴴ * B)
  let H := (1+W)⁻¹ * (1-W)
  let T := (n:ℂ) • (B*Bᴴ)
  let L := (1+T)⁻¹ * (1-T)
  have pe : P*P=P := by simp [P, Matrix.single_mul_single_same]
  have pb : B*P=0 := by
    ext a b
    by_cases h : b=i
    · subst b; simp [P, Matrix.mul_single_apply_same,hb]
    · simp [P,h]
  have ps : Pᴴ=P := by simp [P]
  have hp : P.PosSemidef := by
    simpa only [ps,pe] using posSemidef_conjTranspose_mul_self P
  have hw : W.PosSemidef := hp.add ((posSemidef_conjTranspose_mul_self B).smul (by positivity : (0:ℂ) ≤ n))
  have ht : T.PosSemidef := (posSemidef_self_mul_conjTranspose B).smul (by positivity : (0:ℂ) ≤ n)
  have pw : P*W=P := by
    have bp : P*Bᴴ=0 := by
      simpa only [Matrix.conjTranspose_mul,ps,Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose pb
    simp only [W,Matrix.mul_add,pe,Matrix.mul_smul,← Matrix.mul_assoc,bp, Matrix.zero_mul,smul_zero,add_zero]
  have bw : B*W=T*B := by
    simp only [W,T,Matrix.mul_add,pb,zero_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have he : (1+W)*H=1-W := solve hw _
  have leq : (1+T)*L=1-T := solve ht _
  have ph : P*H=0 := by
    have e := congrArg (fun Y => P*Y) he
    simp only [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,pw,sub_self, Matrix.add_mul] at e
    ext a b
    have g := congrArg (fun Z : Sq => Z a b) e
    simp only [Matrix.add_apply,Matrix.zero_apply] at g ⊢
    linear_combination (1/2:ℂ)*g
  have bh : B*H=L*B := by
    have b1 : (1+T)*B = B*(1+W) := by rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,bw]
    have b2 : (1-T)*B = B*(1-W) := by rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,bw]
    have e : (1+T)*(B*H)=(1+T)*(L*B) := by
      rw [← Matrix.mul_assoc, b1, Matrix.mul_assoc,he,← b2,← leq,Matrix.mul_assoc]
    have g := congrArg (fun A => (1+T)⁻¹*A) e
    simpa only [← Matrix.mul_assoc,(left ht).2,Matrix.one_mul] using g
  have wh : (W*H).trace = (T*L).trace := by
    have e : (Bᴴ * (B*H)).trace = ((B*Bᴴ)*L).trace := by
      rw [bh,trace_mul_comm, Matrix.mul_assoc,trace_mul_comm L]
    rw [show W*H = (n:ℂ) • (Bᴴ*(B*H)) by
      rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl, Matrix.add_mul,ph,zero_add,Matrix.smul_mul,Matrix.mul_assoc],
      trace_smul, e]
    rw [show T=(n:ℂ) • (B*Bᴴ) from rfl, Matrix.smul_mul,trace_smul]
  have wt : W.trace = 1+T.trace := by
    simp only [W,P,T,trace_add,trace_single_eq_same,trace_smul,trace_mul_comm Bᴴ]
  have tr : H.trace = L.trace := by
    have e := congrArg Matrix.trace he
    have f := congrArg Matrix.trace leq
    have dim : (n:ℂ)=(↑(n-1:ℕ):ℂ)+1 := by
      rw [Nat.cast_sub (show 1≤n by have := i.isLt; omega), Nat.cast_one]; ring
    simp only [Matrix.add_mul, Matrix.one_mul,trace_add,trace_sub,trace_one,Fintype.card_fin,wt,wh] at e f
    linear_combination e - f + dim
  refine ⟨?_, hw,ph⟩
  change ((1-W)*H).trace = ((1-T)*L).trace
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sub,tr,wh]


lemma row {B : Matrix (Fin (n-1)) (Fin n) ℂ} (i : Fin n) (hb : ∀ a, B a i = 0) :
    let W : Sq := Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    let T := (n:ℂ) • (B*Bᴴ)
    ∑ j, ∑ k, ((CFC.sqrt T) j k).im ^ 2 ≤
      (∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, normSq ((B * H) j l)) := by
  let P : Sq := Matrix.single i i (1:ℂ)
  let W : Sq := P + (n:ℂ) • (Bᴴ * B)
  let H := (1+W)⁻¹ * (1-W)
  let T := (n:ℂ) • (B*Bᴴ)
  let L := (1+T)⁻¹ * (1-T)
  obtain ⟨tr,hw,ph⟩ := transfer i hb
  change W.PosSemidef at hw
  change ((1-W)*H).trace = ((1-T)*L).trace at tr
  have ht : T.PosSemidef := (posSemidef_self_mul_conjTranspose B).smul (by positivity : (0:ℂ) ≤ n)
  have he : (1+W)*H=1-W := solve hw _
  have leq : (1+T)*L=1-T := solve ht _
  change P*H=0 at ph
  have ec : (1-W)*H = Hᴴ * H + (n:ℂ) • ((B*H)ᴴ*(B*H)) := by
    rw [← cost hw he,Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,
      show W*H=(n:ℂ) • (Bᴴ*(B*H)) by
        rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,ph,zero_add,Matrix.smul_mul,Matrix.mul_assoc],
      Matrix.mul_add,Matrix.mul_smul,Matrix.conjTranspose_mul B H,Matrix.mul_assoc Hᴴ Bᴴ]
  have sq := sqrt_cost ht leq
  rw [← tr,ec,trace_add,trace_smul,smul_eq_mul,Complex.add_re,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,frob,frob] at sq
  exact sq.trans (add_le_add (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg (H i l)))) le_rfl)

end
end QPolarRow

theorem qubit_polar_row_imbalance_le_dispersion {n : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) :
    open MatrixOrder ComplexOrder in
    (∑ i : Fin n,
      let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun j k => QFlat.off (A j) i k
      let C := CFC.sqrt ((n:ℂ) • (B * B.conjTranspose))
      ∑ j, ∑ k, ((C j k).im)^2) ≤ qubit_row_dispersion A := by
  unfold qubit_row_dispersion
  refine Finset.sum_le_sum fun i _ => ?_
  exact QPolarRow.row (B := Matrix.of fun j k => QFlat.off (A j) i k) i
    (fun a => by simp [QFlat.off])
