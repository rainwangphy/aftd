import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.M

/-!
# flat_transverse_trace_identity

Topic: quantum   Node: 7c53f75e0d28

Provenance: helper lemma. Tensor expansion for OP-4076. Experiments 71226–71235 motivated the identity.

Let A and B be two families of m Hermitian r by r complex matrices. Suppose trace(Aᵢ Aⱼ)=δᵢⱼ and trace(Aᵢ Bⱼ)=0 for all i,j. Then four times flat_transverse_energy A B is the sum of the real parts of trace(Bᵢ²) plus twice the real part of the sum over i,j of trace(Aᵢ Aⱼ Bᵢ Bⱼ).
-/

open scoped Matrix Kronecker
open Matrix Finset
namespace FlatResponse
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
variable {r m : ℕ}
abbrev Sq (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Pair (r : ℕ) := Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ
def flipM (r : ℕ) : Pair r := Matrix.of fun i j => if i.swap = j then 1 else 0
def proj (r : ℕ) := (2 : ℂ)⁻¹ • (1 + flipM r)
lemma left (X : Pair r) (i j) : (flipM r * X) i j = X i.swap j := by
  simp [Matrix.mul_apply,flipM,ite_mul]
lemma right (X : Pair r) (i j) : (X * flipM r) i j = X i j.swap := by
  have h (t : Fin r × Fin r) : t.swap = j ↔ t = j.swap := by
    simp [← Prod.swap_inj (p := t) (q := j.swap)]
  simp [Matrix.mul_apply,flipM,h,mul_ite]
lemma flip_sq (r : ℕ) : flipM r * flipM r = 1 := by
  ext i j : 1
  rw [left]
  simp [flipM,Matrix.one_apply]
lemma proj_sq (r : ℕ) : proj r * proj r = proj r := by
  unfold proj
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one,flip_sq,add_comm (flipM r) 1,← two_smul ℂ,smul_smul]
  norm_num
lemma proj_star (r : ℕ) : (proj r)ᴴ = proj r := by
  have h : (flipM r)ᴴ = flipM r := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [flipM,Prod.mk.injEq,and_comm,eq_comm]
  simp [proj,h]
lemma flip_kron (X Y : Sq r) :
    flipM r * (X ⊗ₖ Y) * flipM r = (Y ⊗ₖ X) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [right,left]
  simp [mul_comm]
lemma trace_flip (X Y : Sq r) :
    (flipM r * (X ⊗ₖ Y)).trace = (X * Y).trace := by
  simp only [Matrix.trace,diag_apply,left,Fintype.sum_prod_type,Prod.swap_prod_mk,
    kronecker_apply]
  simp only [Matrix.mul_apply]
  rw [sum_comm]
lemma reduce (M : Pair r) (hm : Mᴴ = M) :
    4 * ((proj r * M * proj r)ᴴ * (proj r * M * proj r)).trace =
    (M*M).trace + 2*(flipM r * (M*M)).trace + (flipM r * M * flipM r * M).trace := by
  have e : (proj r * M * proj r)ᴴ = proj r * M * proj r := by
    rw [conjTranspose_mul,conjTranspose_mul,proj_star,hm,Matrix.mul_assoc]
  rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (proj r) (proj r),
      proj_sq,Matrix.trace_mul_comm _ (proj r),← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,proj_sq]
  have h : ((M * flipM r) * M).trace = (flipM r * (M*M)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm M,Matrix.mul_assoc]
  simp only [proj, Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,trace_smul,smul_eq_mul,trace_add,h,Matrix.mul_assoc (flipM r) M M]
  ring
lemma cross (A B : Fin m → Sq r)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (ho : ∀ i j, (A i * B j).trace = 0) :
    let M := ∑ i, A i ⊗ₖ B i
    (M*M).trace + 2*(flipM r * (M*M)).trace + (flipM r * M * flipM r * M).trace =
    (∑ i, (B i * B i).trace) + 2 * ∑ i, ∑ j, (A i * A j * (B i * B j)).trace := by
  dsimp only
  have hz (i j) : (B i * A j).trace = 0 := by rw [trace_mul_comm,ho]
  simp only [Matrix.sum_mul, Matrix.mul_sum, flip_kron, ← mul_kronecker_mul, trace_sum,
    trace_kronecker, trace_flip,hz,hg]
  simp [ite_mul]
  rw [sum_comm]
end
end FlatResponse
open FlatResponse

theorem flat_transverse_trace_identity {r m : ℕ}
    (A B : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, (B i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (ho : ∀ i j, (A i * B j).trace = 0) :
    4 * flat_transverse_energy A B =
      (∑ i, (B i * B i).trace.re) + 2 * (∑ i, ∑ j, (A i * A j * (B i * B j)).trace).re := by
  let M := ∑ i, A i ⊗ₖ B i
  have hM : Mᴴ = M := by
    unfold M
    rw [Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_kronecker,(ha i).eq,(hb i).eq]
  have h := congrArg Complex.re ((reduce M hM).trans (cross A B hg ho))
  change 4 * ((proj r * M * proj r)ᴴ * (proj r * M * proj r)).trace.re = _
  norm_num [Complex.mul_re,Complex.re_sum] at h ⊢
  exact h
