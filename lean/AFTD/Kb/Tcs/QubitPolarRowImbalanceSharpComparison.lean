import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPolarRowImbalanceLeDispersion
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.G

/-!
# qubit_polar_row_imbalance_sharp_comparison

Topic: quantum   Node: 3d9cba4ce9c4

Provenance: helper lemma. Sharper estimate toward the row dispersion step for OP-3544, motivated by the compression loss of arXiv:2612.14414 equation (3). IN-2187, experiment 65881. Reuses the comparison of the two Gram matrices from qubit_polar_row_imbalance_le_dispersion.

For any natural number n and any family of n−1 complex n by n matrices, let B_i stack their rows at index i with entry i set to zero. Write C_i for the positive square root of n B_i B_iᴴ. Then 2(4√2−5) times the sum over i of the squares of all entrywise imaginary parts of C_i is at most qubit_row_dispersion of the family.
-/

namespace QPolarRow
open Complex Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def cst : ℝ := 4*Real.sqrt 2-5
def cost1 (s : ℝ) := (1-s^2)^2/(1+s^2)

lemma two_cost {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cst*(s-t)^2 ≤ cost1 s + cost1 t := by
  let a := s*t
  let b := (s-t)^2
  let d := 6-4*Real.sqrt 2
  have h : 0 ≤ d := by
    unfold d
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have e : (cost1 s + cost1 t - cst*b)*((1+s^2)*(1+t^2)) =
      d*(b-(1+Real.sqrt 2)*(1-a))^2 + d*a*(3+a)*b+2*a*(1-a)^2 := by
    have pe : (1+s^2:ℝ) ≠ 0 := by positivity
    have pf : (1+t^2:ℝ) ≠ 0 := by positivity
    unfold cost1
    rw [sub_mul,add_mul,← mul_assoc ((1-s^2)^2/(1+s^2)),div_mul_cancel₀ _ pe,
      mul_comm (1+s^2) (1+t^2),← mul_assoc ((1-t^2)^2/(1+t^2)),div_mul_cancel₀ _ pf]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    unfold a b d cst
    ring_nf
    simp only [sq,show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ,sq]]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (1+s^2)*(1+t^2) by positivity)
  change 0 ≤ (cost1 s + cost1 t - cst*b)*((1+s^2)*(1+t^2))
  rw [e]
  have ha : 0 ≤ a := mul_nonneg hs ht
  have hb : 0 ≤ b := sq_nonneg _
  positivity

lemma trace_uv {U : Mat} (hu : U * Uᴴ = 1) (X : Mat) :
    (Uᴴ*X*U).trace = X.trace := by rw [trace_mul_cycle,hu,Matrix.one_mul]

lemma doubly {Q : Mat} (hq : Qᴴ*Q=1) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    cst*(∑ i, ∑ j, normSq (Q i j) * (s i-s j)^2) ≤ 2*∑ i, cost1 (s i) := by
  have hq' := mul_eq_one_comm.mp hq
  have row (i : Fin n) : ∑ j, normSq (Q i j)=1 := by
    have v := congrArg (fun M : Mat => (M i i).re) hq'
    simpa [Matrix.mul_apply,Complex.mul_conj] using v
  have col (j : Fin n) : ∑ i, normSq (Q i j)=1 := by
    have v := congrArg (fun M : Mat => (M j j).re) hq
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] at v
    simpa [mul_comm (conj _) _,Complex.mul_conj] using v
  rw [mul_sum]
  refine le_trans (b := ∑ i, ∑ j, (normSq (Q i j)*cost1 (s i)+normSq (Q i j)*cost1 (s j))) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (two_cost (hs i) (hs j)) (normSq_nonneg _)
  · simp only [sum_add_distrib,← sum_mul,row,one_mul]
    rw [sum_comm (f:=fun i j => normSq (Q i j)*cost1 (s j))]
    simp only [← sum_mul,col,one_mul,two_mul,le_refl]

lemma moment {C U : Mat} (hc : C.IsHermitian) (hu : Uᴴ*U=1) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (he : C*U=U*diagonal (fun i => (s i:ℂ))) :
    (2*cst)*(∑ i, ∑ j, (C i j).im^2) ≤ ∑ i, cost1 (s i) := by
  let D : Mat := diagonal fun i => (s i:ℂ)
  change C*U=U*D at he
  let Q := Uᵀ*U
  let X := C-Cᵀ
  let Y := Uᵀ*X*U
  have uv := mul_eq_one_comm.mp hu
  have ut : (Uᵀ)ᴴ*Uᵀ=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose] using congrArg Matrix.transpose uv
  have uq : Qᴴ*Q=1 := by
    rw [show Q=Uᵀ*U from rfl, Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ Uᵀ,ut,Matrix.one_mul,hu]
  have e : Y=Q*D-D*Q := by
    have tr : Uᵀ*Cᵀ=D*Uᵀ := by
      simpa only [Matrix.transpose_mul, show Dᵀ=D from Matrix.diagonal_transpose _] using congrArg Matrix.transpose he
    unfold Y X Q
    rw [Matrix.mul_sub,Matrix.sub_mul,tr,Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc]
  have f : (Yᴴ*Y).trace=(Xᴴ*X).trace := by
    unfold Y
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Uᵀ)ᴴ Uᵀ,ut,Matrix.one_mul]
    rw [← Matrix.mul_assoc Xᴴ X,← Matrix.mul_assoc,trace_uv uv]
  have v (i j : Fin n) : normSq (Y i j) = normSq (Q i j)*(s i-s j)^2 := by
    rw [e,Matrix.sub_apply,show D=diagonal (fun i => (s i:ℂ)) from rfl,
      Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (s i:ℂ),← mul_sub,
      map_mul,← Complex.ofReal_sub,Complex.normSq_ofReal]
    ring
  have w (i j : Fin n) : normSq (X i j) = 4*(C i j).im^2 := by
    have rel : C j i = conj (C i j) := (hc.apply j i).symm
    simp only [X, Matrix.sub_apply,Matrix.transpose_apply,rel,Complex.normSq_apply,
      sub_re,sub_im,conj_re,conj_im]
    ring
  have q := congrArg Complex.re f
  simp only [frob,v,w,← mul_sum] at q
  have low := doubly uq s hs
  rw [q] at low
  linarith


lemma sharp_cost {T : Mat} (ht : T.PosSemidef) {L : Mat} (hl : (1+T)*L=1-T) :
    (2*cst)*(∑ i, ∑ j, ((CFC.sqrt T) i j).im^2) ≤ ((1-T)*L).trace.re := by
  let C := CFC.sqrt T
  have hc : C.PosSemidef := (CFC.sqrt_nonneg T).posSemidef
  have sq : C*C=T := CFC.sqrt_mul_sqrt_self _ ht.nonneg
  let U : Mat := hc.1.eigenvectorUnitary
  let s := hc.1.eigenvalues
  let D : Mat := diagonal fun i => (s i:ℂ)
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hc.1.eigenvectorUnitary
  have ev : C*U=U*D := by
    have e : C=U*D*Uᴴ := by
      simpa [U,D,s,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hc.1.spectral_theorem
    rw [e,Matrix.mul_assoc,hu,Matrix.mul_one]
  have eu : T*U=U*(D*D) := by rw [← sq,Matrix.mul_assoc,ev,← Matrix.mul_assoc,ev,Matrix.mul_assoc]
  have ue : Uᴴ*T=(D*D)*Uᴴ := by
    have g := congrArg Matrix.conjTranspose eu
    have hd : Dᴴ=D := by simp [D]
    simpa only [Matrix.conjTranspose_mul,ht.isHermitian.eq,hd] using g
  let K := Uᴴ*L*U
  have h1 : (1+D*D)*K=1-D*D := by
    have g := congrArg (fun A => Uᴴ*A*U) hl
    change Uᴴ*((1+T)*L)*U=Uᴴ*(1-T)*U at g
    simp only [Matrix.add_mul, Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,ue,hu] at g
    simpa only [K,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] using g
  have eq : Uᴴ*((1-T)*L)*U=(1-D*D)*K := by
    rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,ue,Matrix.sub_mul,Matrix.sub_mul]
    simp only [K,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  refine (moment hc.1 hu s hc.eigenvalues_nonneg ev).trans_eq ?_
  rw [← trace_uv (mul_eq_one_comm.mp hu) ((1-T)*L),eq,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have a := congrArg (fun A : Mat => A i i) h1
  simp only [D,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq,Matrix.diag_apply] at a ⊢
  have r := congrArg Complex.re a
  simp [cost1] at r ⊢
  apply (div_eq_iff (show (1+s i^2:ℝ) ≠ 0 by positivity)).mpr
  linear_combination (1-s i^2)*(-r)

lemma sharp_row {B : Matrix (Fin (n-1)) (Fin n) ℂ} (i : Fin n) (hb : ∀ a, B a i = 0) :
    let W : Mat := Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    let T := (n:ℂ) • (B*Bᴴ)
    (2*cst)*(∑ j, ∑ k, ((CFC.sqrt T) j k).im ^ 2) ≤
      (∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, normSq ((B * H) j l)) := by
  let P : Mat := Matrix.single i i (1:ℂ)
  let W : Mat := P + (n:ℂ) • (Bᴴ * B)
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
  have sq := sharp_cost ht leq
  rw [← tr,ec,trace_add,trace_smul,smul_eq_mul,Complex.add_re,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,frob,frob] at sq
  exact sq.trans (add_le_add (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg (H i l)))) le_rfl)

end
end QPolarRow

theorem qubit_polar_row_imbalance_sharp_comparison {n : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) :
    open MatrixOrder ComplexOrder in
    (2*(4*Real.sqrt 2-5)) * (∑ i : Fin n,
      let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun j k => QFlat.off (A j) i k
      let C := CFC.sqrt ((n:ℂ) • (B * B.conjTranspose))
      ∑ j, ∑ k, ((C j k).im)^2) ≤ qubit_row_dispersion A := by
  unfold qubit_row_dispersion
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact QPolarRow.sharp_row (B := Matrix.of fun j k => QFlat.off (A j) i k) i
    (fun a => by simp [QFlat.off])
