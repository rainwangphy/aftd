import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersionOfTightFrameMinimum
import AFTD.Kb.Tcs.QubitCompressionLossRigidityOfCommonZeroDiagonalBasis
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitPolarRowImbalanceLeDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# qubit_compression_loss_resolvent_density

Topic: quantum   Node: 76efddffa085

Provenance: helper lemma. OP-3544. Step toward qubit_extremal_row_dispersion_lt for the compression objective of arXiv:2612.14414 equation (3). IN-2208, experiments 72787, 72790 and 72798.

Let n be at least four and let A consist of n−1 trace-orthonormal Hermitian matrices of size n. Suppose the loss of every orthonormal two-frame is at least 2/n. For each i let Pᵢ be the ith coordinate projector and Hᵢ the matrix used to define qubit_row_dispersion. Take any complex n by n matrix Yᵢ with zero ith row and YᵢYᵢᴴ = (I−Pᵢ+Hᵢ)(I−Pᵢ+Hᵢ)ᴴ. For every column x of Yᵢ of squared norm t, charge the sum over observables Aⱼ of |t(Aⱼ)ᵢᵢ−xᴴAⱼx|²/t, charging zero for a zero column. Then n times the total charge over all i and columns is at least four times the sum of n times the diagonal mass, the row dispersion, and twice the sum of the squared Frobenius norms of Hᵢ.
-/

namespace QDensity
open Matrix Complex Finset QPairs
open scoped ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
local notation "Rect" => Matrix (Fin (n-1)) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

def center (A : Fam) (i : Fin n) (x : V) : ℝ :=
  (∑ a, normSq ((QPairs.sq x : ℂ) * A a i i - E x (A a *ᵥ x))) / QPairs.sq x

lemma pair_value (h : QFlat.herm A) (i : Fin n) (x : V) :
    2 * qubit_compression_loss A (pair (e i) x) =
    (∑ a, normSq (A a i i - E x (A a *ᵥ x))) + 4 * ∑ a, normSq ((A a *ᵥ x) i) := by
  simp only [qubit_compression_loss,in1920_tl_normsq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  let Q := pair (e i) x
  let M := Qᴴ * A a * Q
  have block (j k : Fin 2) : M j k = E (![e i,x] j) (A a *ᵥ ![e i,x] k) := by
    simp only [M,Matrix.mul_assoc,Q,pair,Matrix.mul_apply,conjTranspose_apply,
      Matrix.of_apply,E,dotProduct,Pi.star_apply,Matrix.mulVec]
  have hh : Mᴴ=M := by simp [M,(h a).eq, Matrix.mul_assoc]
  have hs : conj (M 0 1) = M 1 0 := congrFun (congrFun hh 1) 0
  change 2 * (normSq (M 0 0 - M 1 1) / 2 + normSq (M 0 1) + normSq (M 1 0)) = _
  rw [← hs,normSq_conj,block,block,block]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,e_E]
  have ee : (A a *ᵥ e i) i = A a i i := by simp [Matrix.mulVec,dotProduct,e,Pi.single_apply,mul_ite]
  rw [ee]
  ring

lemma column (hn : 0<n) (h : QFlat.herm A) (hl : QFlat.large A) (i : Fin n) (x : V)
    (hx : x i = 0) :
    4*(QPairs.sq x - (n:ℝ) * ∑ a, normSq ((A a *ᵥ x) i)) ≤ (n:ℝ) * center A i x := by
  rcases (sq_nonneg' x).eq_or_lt with hz|hp
  · have z := sq_zero hz.symm
    subst x
    simp [center,QPairs.sq,E]
  obtain ⟨r,hr,hu⟩ := rescale hp
  have hh : E (e i) (r • x) = 0 := by simp [E_smul,hx]
  have low := hl _ (pair_frame (sq_e i) hu hh)
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)] at low
  have p := pair_value h i (r • x)
  have s (a : Fin (n-1)) :
      normSq r * normSq ((QPairs.sq x:ℂ)*A a i i - E x (A a *ᵥ x)) / QPairs.sq x =
      normSq (A a i i - E (r • x) (A a *ᵥ (r • x))) := by
    have id : A a i i - E (r • x) (A a *ᵥ (r • x)) =
        (normSq r:ℂ) * ((QPairs.sq x:ℂ)*A a i i - E x (A a *ᵥ x)) := by
      rw [Matrix.mulVec_smul,smul_E,E_smul,mul_sub,← mul_assoc (normSq r:ℂ),← ofReal_mul,hr,
        ofReal_one,one_mul,normSq_eq_conj_mul_self]
      ring
    rw [id,normSq_mul,normSq_ofReal,div_eq_iff hp.ne']
    rw [show normSq r * normSq r * normSq ((QPairs.sq x:ℂ)*A a i i - E x (A a *ᵥ x)) * QPairs.sq x = normSq r * normSq ((QPairs.sq x:ℂ)*A a i i - E x (A a *ᵥ x)) * (normSq r * QPairs.sq x) by ring,hr,mul_one]
  simp_rw [← s, Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,normSq_mul] at p
  rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,mul_div_assoc] at p
  change 2 * _ = normSq r * center A i x + 4 * (normSq r * _) at p
  have q : 4 ≤ (normSq r * center A i x + 4 * (normSq r * ∑ a, normSq ((A a *ᵥ x) i))) * n := by
    rw [← p]
    linarith only [low]
  have u := mul_le_mul_of_nonneg_right q hp.le
  linear_combination u + ((center A i x + 4 * ∑ a, normSq ((A a *ᵥ x) i)) * n) * hr
open QPolarRow

lemma resolvent {B : Rect} (i : Fin n) (hb : ∀ a, B a i = 0) (Y : Sq) (hy : ∀ j, Y i j = 0) :
    let P := (Matrix.single i i (1:ℂ) : Sq)
    let W := P + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    Y * Yᴴ = (1-P+H)*(1-P+H)ᴴ →
    (∑ k, ∑ l, normSq (Y k l)) - (n:ℝ) * (∑ j, ∑ l, normSq ((B*Y) j l)) =
      ((n:ℝ)-1 - (n:ℝ) * (∑ j, ∑ l, normSq (B j l))) +
      ((∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, normSq ((B * H) j l))) +
      2 * (∑ k, ∑ l, normSq (H k l)) := by
  intro P W H hd
  obtain ⟨_,hw,ph⟩ := transfer i hb
  change W.PosSemidef at hw
  change P*H=0 at ph
  have he : (1+W)*H=1-W := solve hw _
  have hh := QResolution.hermH hw he
  have hp : Pᴴ=P := by simp [P]
  have hhP : H*P=0 := by
    simpa only [conjTranspose_mul,hp,hh,conjTranspose_zero] using congrArg Matrix.conjTranspose ph
  have hi : ∀ j, H i j = 0 := fun j => by
    simpa [P,Matrix.single_mul_apply_same] using congrFun (congrFun ph i) j
  have py : P*Y=0 := by
    ext a b
    by_cases e : a=i
    · subst a; simp [P,Matrix.single_mul_apply_same,hy]
    · simp [P,e]
  have pp : P*P=P := by simp [P,Matrix.single_mul_single_same]
  have bp : B*P=0 := by
    ext a b
    by_cases e : b=i
    · subst b; simp [P,Matrix.mul_single_apply_same,hb]
    · simp [P,e]
  have tp : (1-W)*P=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,
      pp,Matrix.smul_mul,Matrix.mul_assoc,bp,Matrix.mul_zero,smul_zero,add_zero,sub_self]
  have th : (1-W) + (1-W)*H = H+H := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    rw [Matrix.add_mul,Matrix.one_mul] at he
    linear_combination (norm := abel) -he
  have dh : (1-W)*(Y*Yᴴ) = (1-W)+(1-W)*H + (Hᴴ*H+Hᴴ*H) := by
    rw [hd,conjTranspose_add,conjTranspose_sub,conjTranspose_one,hp,hh,
      ← Matrix.mul_assoc, Matrix.mul_add (1-W) (1-P), Matrix.mul_sub (1-W), Matrix.mul_one,
      tp,sub_zero, th, Matrix.mul_add (H+H), Matrix.mul_sub,Matrix.mul_one,
      Matrix.add_mul _ _ P,hhP,add_zero,sub_zero,Matrix.add_mul]
  have ec : (1-W)*H = Hᴴ * H + (n:ℂ) • ((B*H)ᴴ*(B*H)) := by
    rw [← cost hw he,Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,
      show W*H=(n:ℂ) • (Bᴴ*(B*H)) by
        rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,ph,zero_add,Matrix.smul_mul,Matrix.mul_assoc],
      Matrix.mul_add,Matrix.mul_smul,Matrix.conjTranspose_mul B H,Matrix.mul_assoc Hᴴ Bᴴ]
  have cy : Yᴴ*((1-W)*Y) = Yᴴ*Y - (n:ℂ) • ((B*Y)ᴴ*(B*Y)) := by
    rw [Matrix.sub_mul,Matrix.one_mul,show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,py,
      zero_add,Matrix.smul_mul,Matrix.mul_assoc, Matrix.mul_sub,Matrix.mul_smul,
      Matrix.conjTranspose_mul B Y,Matrix.mul_assoc Yᴴ Bᴴ]
  have tr : (Yᴴ*((1-W)*Y)).trace = ((1-W)+(1-W)*H+(Hᴴ*H+Hᴴ*H)).trace := by
    rw [trace_mul_comm,Matrix.mul_assoc,dh]
  have pt : P.trace = 1 := by simp [P,Matrix.trace,Matrix.single_apply]
  rw [cy,ec,show W=P+(n:ℂ) • (Bᴴ*B) from rfl] at tr
  have r := congrArg Complex.re tr
  simp only [trace_sub,trace_add,trace_smul,trace_one,pt,Fintype.card_fin,
    smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,zero_mul,sub_zero,frob] at r
  simp only [hi,map_zero,sum_const_zero,add_zero]
  linarith only [r]

lemma byrow (hn : 0<n) (h : QFlat.herm A) (hl : QFlat.large A)
    (i : Fin n) (Y : Sq) (hy : ∀ j, Y i j = 0) :
    let B : Rect := Matrix.of fun a k => QFlat.off (A a) i k
    4 * ((∑ k, ∑ l, normSq (Y k l)) - (n:ℝ) * (∑ a, ∑ l, normSq ((B*Y) a l))) ≤
      (n:ℝ) * ∑ l, center A i (Y.col l) := by
  intro B
  have eq (a : Fin (n-1)) (l : Fin n) :
      (A a *ᵥ Y.col l) i = (B*Y) a l := by
    simp only [Matrix.mulVec,dotProduct,Matrix.col_apply,Matrix.mul_apply,B,Matrix.of_apply]
    apply sum_congr rfl
    intro k _
    by_cases hk : i=k
    · subst k; simp [hy]
    · simp [QFlat.off,hk]
  have b (l : Fin n) := column hn h hl i (Y.col l) (hy l)
  simp only [eq,QPairs.sq_sum,Matrix.col_apply] at b
  have w := sum_le_sum (s:=univ) (fun l _ => b l)
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_comm (f:=fun l k => normSq (Y k l)),sum_comm (f:=fun l a => normSq ((B*Y) a l))] at w
  exact w

end
end QDensity

open Matrix Finset Complex in
open scoped ComplexConjugate in
theorem qubit_compression_loss_resolvent_density {n : ℕ} (hn : 4 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, (A a).IsHermitian)
    (g : ∀ a b, (A a * A b).trace = if a=b then 1 else 0)
    (hl : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 →
      2/(n:ℝ) ≤ qubit_compression_loss A Q)
    (Y : Fin n → Matrix (Fin n) (Fin n) ℂ) (hy : ∀ i l, Y i i l = 0) :
    let B : Fin n → Matrix (Fin (n-1)) (Fin n) ℂ :=
      fun i => Matrix.of fun a k => QFlat.off (A a) i k
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Matrix.single i i (1:ℂ)
    let W := fun i => P i + (n:ℂ) • ((B i)ᴴ * B i)
    let H := fun i => (1+W i)⁻¹ * (1-W i)
    (∀ i, Y i * (Y i)ᴴ = (1-P i+H i)*(1-P i+H i)ᴴ) →
    4 * ((n:ℝ) * QFlat.diagMass A + qubit_row_dispersion A +
      2 * ∑ i, ∑ k, ∑ l, normSq (H i k l)) ≤
      (n:ℝ) * ∑ i, ∑ l,
        let x := (Y i).col l
        let t := ∑ k, normSq (x k)
        (∑ a, normSq ((t:ℂ) * A a i i - star x ⬝ᵥ (A a *ᵥ x))) / t := by
  intro B P W H hd
  have res (i : Fin n) := QDensity.resolvent (B:=B i) i
    (fun a => by simp [B,QFlat.off]) (Y i) (hy i) (hd i)
  have br (i : Fin n) := QDensity.byrow (by omega : 0<n) (A:=A) h hl i (Y i) (hy i)
  dsimp only at br res
  have eq : ∑ i, ∑ a, ∑ k, normSq (B i a k) = QFlat.mass A := by
    rw [sum_comm]
    rfl
  have v (i : Fin n) :
      4 * (((n:ℝ)-1 - (n:ℝ) * (∑ j, ∑ l, normSq (B i j l))) +
        ((∑ k, ∑ l, normSq (H i k l)) + (∑ l, normSq (H i i l)) +
        (n:ℝ) * (∑ j, ∑ l, normSq ((B i * H i) j l))) +
        2 * (∑ k, ∑ l, normSq (H i k l))) ≤
        (n:ℝ) * ∑ l, QDensity.center A i ((Y i).col l) := by
    rw [← res i]
    exact br i
  have r := sum_le_sum (s:=univ) (fun i _ => v i)
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,
    sum_sub_distrib,← Finset.mul_sum (s:=univ) (a:=(n:ℝ)),eq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum (s:=univ) (a:=(2:ℝ))] at r
  have mass := QFlat.sum_diag_mass (A:=A) h g
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at mass
  rw [show (n:ℝ)*(n-1) - (n:ℝ)*QFlat.mass A = (n:ℝ)*QFlat.diagMass A by
    linear_combination -(n:ℝ) * mass] at r
  simp only [QDensity.center,QPairs.sq_sum,QPairs.E] at r
  exact r
