import AFTD.Prelude
import AFTD.Kb.Tcs.QubitLocalMinimumKernelVariation
import AFTD.Kb.Tcs.QubitLocalMinimumVariationEnergy
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitMinimumDiagonalIsotropicVariation
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# qubit_compression_loss_local_minimum_upper

Topic: quantum   Node: 47f298da7c6d

Provenance: original. Related work: OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

For every n≥6, any n−1 complex Hermitian n by n matrices A trace-orthonormal to one another (no tracelessness required), and any complex n by two frame Q with orthonormal columns, assume that for all V sufficiently near Q, orthonormality of the columns of V implies the loss at Q is at most that at V. If the loss f at Q is at least one half, then (n−5)(f−1/2)² ≤ 8f.
-/

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "SqN" => Matrix (Fin n) (Fin n) ℂ

lemma err_eq (B : SqN) (Q Y : Plane n) (h : Qᴴ*Q=1) (e : Qᴴ*Y=0) :
    Qᴴ * QIsotropic.err (gen Q Y) B 0 * Q =
    (4:ℂ) • (Yᴴ*B*Y) - (2:ℂ) • ((Yᴴ*Y)*(Qᴴ*B*Q)) - (2:ℂ) • ((Qᴴ*B*Q)*(Yᴴ*Y)) := by
  let C := gen Q Y
  have d : QIsotropic.den C 0 = 1 := by simp [QIsotropic.den]
  have f : QIsotropic.first C 0 * Q = Y+Y := by
    simp only [QIsotropic.first,d,inv_one,Matrix.mul_one,Matrix.add_mul]
    rw [gen1 Q Y h e]
  have g : QIsotropic.second C 0 * Q = -(Q*(Yᴴ*Y)) + -(Q*(Yᴴ*Y)) := by
    simp only [QIsotropic.second,d,inv_one,Matrix.mul_one,Matrix.add_mul]
    rw [gen2 Q Y h e]
  have a (Z : SqN) : Qᴴ * (Zᴴ*B) * Q = (Z*Q)ᴴ*(B*Q) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have b (Z : SqN) : Qᴴ * (B*Z) * Q = (Qᴴ*B)*(Z*Q) := by simp only [Matrix.mul_assoc]
  have c (Z : SqN) : Qᴴ * (Zᴴ*B*Z) * Q = (Z*Q)ᴴ*B*(Z*Q) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  change Qᴴ * QIsotropic.err C B 0 * Q = _
  rw [QIsotropic.err, Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,a,b,c,f,g]
  simp only [conjTranspose_add,conjTranspose_neg,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply]
  ring

lemma comm_part (S : Two) :
    S * tl S = tl S * S := by
  simp only [tl,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one]

lemma tlemma (S H : Two) (hs : Sᴴ=S) (h : H.trace=1) :
    ((tl S)*(S*H)).trace.re = (loss S - drift S H)/2 := by
  have e : tl S * S = ((loss S : ℂ)/2) • (1:Two) + (S.trace/2) • tl S := by
    rw [← tl_sq S hs]
    conv_rhs => lhs; rhs; unfold tl
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_add_cancel]
  rw [← Matrix.mul_assoc,e,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,h,smul_eq_mul,smul_eq_mul,mul_one]
  unfold drift
  have v : S.trace.im = 0 := by rw [← tr_real S hs]; simp
  simp [Complex.div_ofNat_re,Complex.div_ofNat_im,mul_re,v]
  <;> ring

lemma chord_zero (B : SqN) (Q Y : Plane n) (hb : B.IsHermitian)
    (hq : Qᴴ*Q=1) (e : Qᴴ*Y=0) (hy : en Y=1) :
    chord B (gen Q Y) Q 0 =
      8 * dotR Y (B*Y*tl (Qᴴ*B*Q)) - 4 * loss (Qᴴ*B*Q) +
        4 * drift (Qᴴ*B*Q) (Yᴴ*Y) := by
  let S := Qᴴ*B*Q
  let H := Yᴴ*Y
  have hS := comp_herm Q hb
  have a : (tl S * (H*S)).trace = (tl S * (S*H)).trace := by
    rw [Matrix.trace_mul_cycle',← Matrix.mul_assoc,comm_part, Matrix.mul_assoc]
  have b : (tl S * (Yᴴ*B*Y)).trace.re = dotR Y (B*Y*tl S) := by
    rw [dotR, Matrix.trace_mul_comm (tl S)]
    simp only [Matrix.mul_assoc]
  rw [chord,zero_pow (by decide : 2≠0),zero_mul,add_zero,shift,tl_inner _ _ hS,err_eq B Q Y hq e]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [a,sub_re,sub_re]
  dsimp only [S,H] at b ⊢
  norm_num [Complex.mul_re,b,tlemma _ _ hS (trH Y hy)]
  <;> ring

lemma local_bound (A : Family n) (Q Y : Plane n)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hq : Qᴴ*Q=1) (hy : en Y=1) (ht : test A Q Y = 0)
    (hl : ∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V) :
    qubit_compression_loss A Q - 1/2 ≤ 2*dotR Y (work A (fun i => tl (Qᴴ*A i*Q)) Y) := by
  have e : Qᴴ*Y=0 := congrArg Prod.fst ht
  have d := dsum A Q Y ha hg hq hy
  have g := curvature A Q Y ha hq ht hl
  simp only [fun i => chord_zero (A i) Q Y (ha i) hq e hy,
    sum_add_distrib,sum_sub_distrib,← mul_sum] at g
  rw [asSum,work,dot_sum]
  linarith only [d,g]

lemma upper (n : ℕ) (hn : 6 ≤ n) (A : Family n) (Q : Plane n)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hq : Qᴴ*Q=1)
    (hl : ∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V)
    (hf : 1/2 ≤ qubit_compression_loss A Q) :
    ((n:ℝ)-5)*(qubit_compression_loss A Q - 1/2)^2 ≤ 8 * qubit_compression_loss A Q := by
  let D := fun i => tl (Qᴴ*A i*Q)
  have hd : ∀ i, (D i)ᴴ = D i := fun i => tl_herm _ (comp_herm Q (ha i))
  obtain ⟨Y,ho,ht⟩ := pick A Q (n-5) (by omega)
  have sp := frob A D ha hg hd Y ho
  have lo (i : Fin (n-5)) :
      (qubit_compression_loss A Q - 1/2)^2 ≤ 4 * en (work A D (Y i)) := by
    have p := local_bound A Q (Y i) ha hg hq (one_en ho i) (ht i) hl
    calc
      _ ≤ (2*dotR (Y i) (work A D (Y i)))^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hf) p _
      _ ≤ _ := by nlinarith only [cauchy (Y i) (work A D (Y i)) (one_en ho i)]
  have h := sum_le_sum (s:=univ) fun i _ => lo i
  rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 5≤n),
    ←mul_sum] at h
  norm_num only [Nat.cast_ofNat] at h
  change (∑ i, en (work A D (Y i))) ≤ 2 * qubit_compression_loss A Q at sp
  linarith only [h,sp]
end
end QSpur

theorem qubit_compression_loss_local_minimum_upper (n : ℕ) (hn : 6 ≤ n) (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hq : Q.conjTranspose*Q=1)
    (hl : ∀ᶠ V in nhds Q, V.conjTranspose*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V)
    (hf : 1/2 ≤ qubit_compression_loss A Q) :
    ((n:ℝ)-5)*(qubit_compression_loss A Q - 1/2)^2 ≤ 8 * qubit_compression_loss A Q := by exact QSpur.upper n hn A Q ha hg hq hl hf
