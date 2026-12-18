import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitPolarRowImbalanceLeDispersion
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# qubit_row_dispersion_of_tight_frame_minimum

Topic: quantum   Node: b4f78b3260bd

Provenance: helper lemma. OP-3544. Row dispersion at critical dimension for the compression loss in arXiv:2612.14414, equation (3). IN-2217. Experiment 66766.

For n−1 traceless Hermitian matrices of size n, let D be their total squared diagonal energy. Suppose that for every pair of arrays of n(2n−1) complex n-vectors whose outer products together sum to 2c times the identity, the sum over these vectors v and observables A of (vᴴ A v)²/‖v‖² is at least 2cD, with a zero term at a zero vector. Then n²D is at most twice the row dispersion. This hypothesis compares against tight frames and is stronger than comparison against orthonormal bases.
-/

namespace QResolution
open Matrix Complex Finset QPolarRow
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {n m : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Sq

lemma hermH {W H : Sq} (hw : W.PosSemidef) (hh : (1+W)*H = 1-W) :
    Hᴴ = H := by
  have ht := congrArg Matrix.conjTranspose hh
  simp only [conjTranspose_mul,conjTranspose_add,conjTranspose_sub,conjTranspose_one,hw.isHermitian.eq] at ht
  have e : Hᴴ*((1+W)*H) = (Hᴴ*(1+W))*H := (Matrix.mul_assoc _ _ _).symm
  rw [hh,ht, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,Matrix.one_mul] at e
  rw [Matrix.add_mul,Matrix.one_mul] at hh
  rw [Matrix.mul_add,Matrix.mul_one] at ht
  have v : (2:ℂ) • Hᴴ = (2:ℂ) • H := by
    rw [two_smul ℂ,two_smul ℂ]
    linear_combination (norm := abel) e + ht - hh
  exact (smul_right_injective _ (by norm_num : (2:ℂ)≠0)) v

lemma complete {B : Matrix (Fin (n-1)) (Fin n) ℂ} (i : Fin n) (hb : ∀ a, B a i = 0) :
    let P : Sq := Matrix.single i i (1:ℂ)
    let W : Sq := P + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    let X := (1+H) * Bᴴ
    let J : Matrix (Fin (n-1)) (Fin (n-1)) ℂ := 1 - (n:ℂ) • (B*X)
    (n:ℂ) • (X * Xᴴ) + H * Hᴴ = 1-P ∧
    (Jᴴ*J).trace = (Hᴴ*H).trace ∧ (∀ a, X i a = 0) ∧ (∀ b, H i b = 0) := by
  intro P W H X J
  obtain ⟨_,hw,ph⟩ := transfer i hb
  change W.PosSemidef at hw
  change P*H=0 at ph
  have hh : (1+W)*H = 1-W := solve hw _
  have eh := hermH hw hh
  have hp : Pᴴ=P := by simp [P]
  have pb : P*Bᴴ=0 := by
    ext a b
    by_cases h : a=i
    · subst a; simp [P, Matrix.single_mul_apply_same,hb]
    · simp [P,h]
  have wh : W*(1+H) = 1-H := by
    rw [Matrix.add_mul, Matrix.one_mul] at hh
    rw [Matrix.mul_add, Matrix.mul_one]
    linear_combination (norm := abel) hh
  have xh : Xᴴ = B*(1+H) := by simp [X,eh]
  have bx : (n:ℂ) • (Bᴴ*(B*X)) = (1-H)*Bᴴ := by
    have eq : W * X = (1-H)*Bᴴ := by rw [show X=(1+H)*Bᴴ from rfl,← Matrix.mul_assoc,wh]
    have px : P * X = 0 := by
      rw [show X=(1+H)*Bᴴ from rfl,← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,ph,add_zero,pb]
    rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,px,zero_add,Matrix.smul_mul,Matrix.mul_assoc] at eq
    exact eq
  have xx : (n:ℂ) • (X*Xᴴ) + H*Hᴴ = 1-P := by
    have hw' : (1+H) * W = 1-H := by
      simpa only [conjTranspose_mul,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
        hw.isHermitian.eq,eh] using congrArg Matrix.conjTranspose wh
    have hP : (1+H)*P=P := by
      have a : H*P=0 := by simpa [hp,eh] using congrArg Matrix.conjTranspose ph
      rw [Matrix.add_mul,Matrix.one_mul,a, add_zero]
    rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl, Matrix.mul_add,hP, Matrix.mul_smul,← Matrix.mul_assoc] at hw'
    rw [xh,eh,← Matrix.mul_assoc, ← Matrix.smul_mul,
        show (n:ℂ) • (X*B) = 1-H-P from eq_sub_of_add_eq' hw']
    noncomm_ring [ph]
  have jj : (n:ℂ) • (Xᴴ * X) + Jᴴ * J = 1 := by
    have bb : (B*X)ᴴ=B*X := by rw [conjTranspose_mul,xh,Matrix.mul_assoc]
    have e : (n:ℂ) • ((B*X)ᴴ * (B*X)) = B*((1-H)*Bᴴ) + B*(H*((1-H)*Bᴴ)) := by
      rw [conjTranspose_mul,xh, Matrix.mul_assoc (B*(1+H)), Matrix.mul_assoc B (1+H) (Bᴴ*(B*X)), ← Matrix.mul_smul,
        ← Matrix.mul_smul,bx,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add]
    rw [show J=1-(n:ℂ) • (B*X) from rfl,conjTranspose_sub,conjTranspose_one,
      conjTranspose_smul,Complex.star_def, map_natCast, Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,e,bb]
    rw [xh, show X=(1+H)*Bᴴ from rfl]
    simp only [Matrix.add_mul,Matrix.mul_add, Matrix.sub_mul,Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, smul_add,smul_sub]
    abel
  refine ⟨xx, ?_, ?_, ?_⟩
  · have et := congrArg Matrix.trace xx
    have jt := congrArg Matrix.trace jj
    simp only [P,trace_add,trace_sub,trace_one,trace_single_eq_same,trace_smul,
      Fintype.card_fin,trace_mul_comm Xᴴ, trace_mul_comm Hᴴ] at et jt ⊢
    rw [Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega),Nat.cast_one] at jt
    exact add_left_cancel (jt.trans et.symm)
  · intro a
    have px : P*X=0 := by
      rw [show X=(1+H)*Bᴴ from rfl,← Matrix.mul_assoc,Matrix.mul_add, Matrix.mul_one,ph,add_zero,pb]
    simpa [P, Matrix.single_mul_apply_same] using congrArg (fun Z => Z i a) px
  · intro b
    simpa [P, Matrix.single_mul_apply_same] using congrArg (fun Z => Z i b) ph


def imMass (Z : Matrix (Fin m) (Fin n) ℂ) := ∑ a, ∑ b, (Z a b).im ^ 2

lemma im_le (Z : Matrix (Fin m) (Fin n) ℂ) :
    imMass Z ≤ ∑ a, ∑ b, normSq (Z a b) := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg (Z a b).re]


lemma directions (B : Matrix (Fin (n-1)) (Fin n) ℂ) (i : Fin n) (hb : ∀ a, B a i = 0) :
    let W := Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    ∃ V : Matrix (Fin n) (Fin (n-1) ⊕ Fin n) ℂ,
      V*Vᴴ = 1 - Matrix.single i i (1:ℂ) ∧ (∀ a, V i a = 0) ∧
      (n:ℝ) * (∑ a, ∑ b, ((B * V) a b).im ^ 2) ≤
      (∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ a, ∑ l, normSq ((B*H) a l)) := by
  intro W H
  let X := (1+H) * Bᴴ
  let J : Matrix (Fin (n-1)) (Fin (n-1)) ℂ := 1 - (n:ℂ) • (B*X)
  obtain ⟨xx,jj,hx,hh⟩ := complete i hb
  change (n:ℂ) • (X * Xᴴ) + H * Hᴴ = 1 - Matrix.single i i (1:ℂ) at xx
  change (Jᴴ*J).trace = (Hᴴ*H).trace at jj
  let s : ℝ := Real.sqrt n
  have sr : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have sc : (s:ℂ)*(s:ℂ) = n := by exact_mod_cast (show s*s=(n:ℝ) by rw [← sq,sr])
  refine ⟨Matrix.fromCols ((s:ℂ) • X) H, ?_, ?_, ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_smul,Complex.star_def,Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,sc,xx]
  · change ∀ a, X i a = 0 at hx
    change ∀ a, H i a = 0 at hh
    rintro (a|a) <;> simp [hx,hh]
  · have ix : imMass J = (n:ℝ)^2 * imMass (B*X) := by
      unfold imMass
      simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,sub_im,
        Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,Finset.mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split <;> simp <;> ring
    have ix' := im_le J
    rw [ix,← frob,jj,frob] at ix'
    have h0 := Finset.sum_nonneg (s := univ) (fun l _ => Complex.normSq_nonneg (H i l))
    rw [mul_fromCols, Matrix.mul_smul]
    simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,mul_pow,sr,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [mul_add,← mul_assoc, ← sq]
    exact add_le_add (le_add_of_le_of_nonneg ix' h0) (mul_le_mul_of_nonneg_left (im_le _) (by positivity))


variable {ι : Type} [Fintype ι]

def form (A : Sq) (x : Fin n → ℂ) : ℝ := (star x ⬝ᵥ A *ᵥ x).re
def turn (i : Fin n) (x : Fin n → ℂ) (t : ℝ) : Fin n → ℂ :=
  Pi.single i 1 + ((t:ℂ)*Complex.I) • x

lemma eval_turn (A : Sq) (h : A.IsHermitian) (i : Fin n) (x : Fin n → ℂ) (t : ℝ) :
    form A (turn i x t) = (A i i).re - 2*t*((A *ᵥ x) i).im + t^2 * form A x := by
  have e : star x ⬝ᵥ A *ᵥ Pi.single i 1 = conj ((A *ᵥ x) i) := by
    rw [mulVec_single_one]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.col_apply,
      Matrix.mulVec, map_sum, map_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [show conj (A i a) = A a i from h.apply a i,mul_comm]
  have ei : star (Pi.single i (1:ℂ) : Fin n → ℂ) = Pi.single i (1:ℂ) := by
    ext a
    simp [Pi.single_apply]
  simp only [form,turn,star_add,star_smul,ei,Matrix.mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    single_dotProduct,one_mul,e]
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply,Complex.star_def, map_mul, conj_ofReal, conj_I, add_re, add_im,
    mul_re,mul_im, ofReal_re,ofReal_im, I_re,I_im,neg_re,neg_im,conj_im,conj_re]
  ring

lemma form_one (x : Fin n → ℂ) : form 1 x = ∑ k, normSq (x k) := by
  simp [form,dotProduct,Complex.normSq_apply]

lemma total_form (A : Sq) (i : Fin n) (Y : Matrix (Fin n) ι ℂ)
    (hy : Y*Yᴴ = 1-Matrix.single i i (1:ℂ)) :
    ∑ b, form A (Y.col b) = A.trace.re - (A i i).re := by
  have e : ∀ b, star (Y.col b) ⬝ᵥ A *ᵥ (Y.col b) = (Yᴴ * (A * Y)) b b := by
    intro b
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  simp only [form,e,← Complex.re_sum]
  change (Yᴴ * (A * Y)).trace.re = _
  rw [← Matrix.mul_assoc,trace_mul_cycle,hy,Matrix.sub_mul,Matrix.one_mul,trace_sub,
    trace_single_mul,one_smul,sub_re]


def packet (A : Sq) (i : Fin n) (x : Fin n → ℂ) (t : ℝ) : ℝ :=
  (form A (turn i x t)^2 / form 1 (turn i x t) +
    form A (turn i x (-t))^2 / form 1 (turn i x (-t))) / 2

lemma packet_bound (A : Sq) (h : A.IsHermitian) (i : Fin n) (x : Fin n → ℂ)
    (hx : x i = 0) (t : ℝ) :
    let d := (A i i).re
    let f := form A x
    let r := form 1 x
    let w := ((A *ᵥ x) i).im
    packet A i x t ≤ d^2 + t^2 * (4*w^2+2*d*f-r*d^2) + t^4*(f-r*d)^2 := by
  intro d f r w
  have hr : 0 ≤ r := by
    rw [show r=form 1 x from rfl,form_one]
    exact sum_nonneg fun _ _ => normSq_nonneg _
  have ht : 0 < 1 + t^2*r := by positivity
  unfold packet
  rw [eval_turn A h,eval_turn A h,eval_turn 1 Matrix.isHermitian_one,eval_turn 1 Matrix.isHermitian_one,
      Matrix.one_mulVec,hx,Matrix.one_apply_eq,Complex.one_re,Complex.zero_im,neg_sq]
  change ((d-2*t*w+t^2*f)^2/(1-2*t*0+t^2*r)+(d-2*(-t)*w+t^2*f)^2/(1-2*(-t)*0+t^2*r))/2 ≤ _
  simp only [mul_zero,sub_zero]
  field_simp
  nlinarith only [mul_nonneg hr (sq_nonneg (t^3*(f-r*d))),
    mul_nonneg hr (sq_nonneg (2*t^2*w))]


def remainder (A : Sq) (i : Fin n) (Y : Matrix (Fin n) ι ℂ) :=
  ∑ b, (form A (Y.col b)-form 1 (Y.col b)*(A i i).re)^2

lemma block_bound (A : Sq) (h : A.IsHermitian) (h0 : A.trace=0)
    (i : Fin n) (Y : Matrix (Fin n) ι ℂ)
    (hy : Y*Yᴴ = 1-Matrix.single i i (1:ℂ)) (hi : ∀ b, Y i b = 0) (t : ℝ) :
    (∑ b, packet A i (Y.col b) t) ≤
      (Fintype.card ι:ℝ) * normSq (A i i) +
      t^2 * (4 * (∑ b, ((A*Y) i b).im^2) - ((n:ℝ)+1) * normSq (A i i)) +
      t^4 * remainder A i Y := by
  have ea := total_form A i Y hy
  have ei := total_form 1 i Y hy
  rw [h0,zero_re,zero_sub] at ea
  rw [trace_one,Fintype.card_fin,natCast_re,Matrix.one_apply_eq,one_re] at ei
  have di : (A i i).im = 0 := by
    have e := congrArg Complex.im (show conj (A i i) = A i i from h.apply i i)
    rw [conj_im] at e
    linarith
  have eq : ∀ b, ((A *ᵥ Y.col b) i) = (A * Y) i b := fun b => rfl
  refine (sum_le_sum (s:=univ) (fun b _ => packet_bound A h i (Y.col b) (hi b) t)).trans ?_
  simp only [eq, sum_add_distrib,sum_sub_distrib, ← Finset.mul_sum,← Finset.sum_mul,
    sum_const,card_univ,nsmul_eq_mul,ea,ei,remainder,Complex.normSq_apply,di]
  exact le_of_eq (by ring)

def rows (A : Fam) (i : Fin n) : Matrix (Fin (n-1)) (Fin n) ℂ :=
  Matrix.of fun a k => QFlat.off (A a) i k

def costSum (A : Fam) (Y : Fin n → Matrix (Fin n) ι ℂ) :=
  ∑ i, ∑ a, ∑ b, ((A a * Y i) i b).im^2

lemma select (A : Fam) :
    ∃ Y : Fin n → Matrix (Fin n) (Fin (n-1) ⊕ Fin n) ℂ,
      (∀ i, Y i * (Y i)ᴴ = 1-Matrix.single i i (1:ℂ)) ∧
      (∀ i b, Y i i b = 0) ∧
      (n:ℝ)*costSum A Y ≤ qubit_row_dispersion A := by
  choose Y hY h0 h using fun i => directions (rows A i) i
    (fun a => by simp [rows,QFlat.off])
  refine ⟨Y,hY,h0,?_⟩
  have e (i : Fin n) (a : Fin (n-1)) (b : Fin (n-1) ⊕ Fin n) :
      (A a * Y i) i b = (rows A i * Y i) a b := by
    simp only [rows,Matrix.mul_apply,Matrix.of_apply,QFlat.off]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · subst j; simp [h0]
    · rw [if_neg he]
  unfold costSum qubit_row_dispersion
  simp_rw [e]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => h i


def total (A : Fam) (Y : Fin n → Matrix (Fin n) ι ℂ) (t : ℝ) :=
  ∑ i, ∑ a, ∑ b, packet (A a) i ((Y i).col b) t

lemma bound (A : Fam) (h : ∀ a, (A a).IsHermitian) (h0 : ∀ a, (A a).trace = 0)
    (Y : Fin n → Matrix (Fin n) ι ℂ)
    (hy : ∀ i, Y i * (Y i)ᴴ = 1-Matrix.single i i (1:ℂ)) (hi : ∀ i b, Y i i b = 0)
    (t : ℝ) :
    total A Y t ≤ (Fintype.card ι:ℝ) * QFlat.diagMass A +
      t^2 * (4 * costSum A Y - ((n:ℝ)+1) * QFlat.diagMass A) +
      t^4 * (∑ i, ∑ a, remainder (A a) i (Y i)) := by
  have g := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun a _ => block_bound (A a) (h a) (h0 a) i (Y i) (hy i) (hi i) t
  have d : QFlat.diagMass A = ∑ i, ∑ a, normSq (A a i i) := sum_comm
  unfold total costSum
  rw [d]
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at g
  exact g

lemma tiny (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t^2*a+t^4*b) : 0 ≤ a := by
  by_contra! hn
  let u := -a / (|b|+1)
  have hu : 0 < u := div_pos (neg_pos.mpr hn) (by positivity)
  have e := h (Real.sqrt u)
  rw [show Real.sqrt u ^ 4 = u^2 by rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt hu.le],
    Real.sq_sqrt hu.le] at e
  have f : u*(|b|+1) = -a := div_mul_cancel₀ _ (by positivity)
  have g : a+u*b < 0 := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) hu.le]
  nlinarith only [e,mul_neg_of_pos_of_neg hu g]

lemma need (A : Fam) (h : ∀ a, (A a).IsHermitian) (h0 : ∀ a, (A a).trace = 0)
    (Y : Fin n → Matrix (Fin n) ι ℂ)
    (hy : ∀ i, Y i * (Y i)ᴴ = 1-Matrix.single i i (1:ℂ)) (hi : ∀ i b, Y i i b = 0)
    (hm : ∀ t : ℝ, ((Fintype.card ι:ℝ) + ((n:ℝ)-1)*t^2) * QFlat.diagMass A ≤ total A Y t) :
    (n:ℝ) * QFlat.diagMass A ≤ 2 * costSum A Y := by
  have e : 0 ≤ 4*costSum A Y-2*(n:ℝ)*QFlat.diagMass A := by
    apply tiny _ (∑ i, ∑ a, remainder (A a) i (Y i))
    intro t
    linarith only [(hm t).trans (bound A h h0 Y hy hi t)]
  linarith


lemma dyad (i k l : Fin n) (x : Fin n → ℂ) (t : ℝ) :
    turn i x t k * conj (turn i x t l) + turn i x (-t) k * conj (turn i x (-t) l) =
    2 * ((Matrix.single i i (1:ℂ) : Sq) k l + (t:ℂ)^2*x k*conj (x l)) := by
  simp only [turn, Pi.add_apply,Pi.smul_apply,smul_eq_mul, Complex.ofReal_neg,
    map_add,map_mul,map_neg,conj_ofReal,conj_I,Pi.single_apply,Matrix.single_apply]
  by_cases hk : k=i <;> by_cases hl : l=i <;>
    simp [hk,hl,Ne.symm] <;> ring_nf <;> simp [Complex.I_sq]

lemma tight (Y : Fin n → Matrix (Fin n) ι ℂ)
    (hy : ∀ i, Y i * (Y i)ᴴ = 1-Matrix.single i i (1:ℂ)) (t : ℝ) (k l : Fin n) :
    (∑ i, ∑ b, (turn i ((Y i).col b) t k * conj (turn i ((Y i).col b) t l) +
      turn i ((Y i).col b) (-t) k * conj (turn i ((Y i).col b) (-t) l))) =
      (2:ℂ) * (Complex.ofReal ((Fintype.card ι:ℝ) + ((n:ℝ)-1)*t^2)) * (1:Sq) k l := by
  have e (i : Fin n) : ∑ b, (Y i) k b * conj (Y i l b) =
      (1:Sq) k l - (Matrix.single i i (1:ℂ) : Sq) k l := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Sq => M k l) (hy i)
  have p : ∑ i, (Matrix.single i i (1:ℂ) : Sq) k l = (1:Sq) k l := by
    simp [Matrix.single_apply,Matrix.one_apply,ite_and]
  simp only [dyad,Matrix.col_apply,mul_assoc ((t:ℂ)^2),sum_add_distrib,← Finset.mul_sum,e,
    sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,p,ofReal_add,ofReal_sub,
    ofReal_natCast,ofReal_one,ofReal_mul,ofReal_pow,Fintype.card_fin]
  ring

end
end QResolution

theorem qubit_row_dispersion_of_tight_frame_minimum {n : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, (A a).IsHermitian) (h0 : ∀ a, (A a).trace = 0)
    (hm : ∀ (x y : Fin n → (Fin (n-1) ⊕ Fin n) → Fin n → ℂ) (c : ℝ),
      (∀ k l, (∑ i, ∑ b, (x i b k * star (x i b l) + y i b k * star (y i b l))) =
        (2:ℂ) * (c:ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) k l) →
      2*c*QFlat.diagMass A ≤
        ∑ i, ∑ a, ∑ b,
          ((star (x i b) ⬝ᵥ (Matrix.mulVec (A a) (x i b))).re^2 / (∑ k, Complex.normSq (x i b k)) +
           (star (y i b) ⬝ᵥ (Matrix.mulVec (A a) (y i b))).re^2 / (∑ k, Complex.normSq (y i b k)))) :
    (n:ℝ)^2 * QFlat.diagMass A ≤ 2 * qubit_row_dispersion A := by
  obtain ⟨Y,hy,hi,hc⟩ := QResolution.select A
  have e : (n:ℝ) * QFlat.diagMass A ≤ 2 * QResolution.costSum A Y := by
    apply QResolution.need A h h0 Y hy hi
    intro t
    have v := hm (fun i b => QResolution.turn i ((Y i).col b) t)
      (fun i b => QResolution.turn i ((Y i).col b) (-t))
      ((Fintype.card (Fin (n-1) ⊕ Fin n):ℝ) + ((n:ℝ)-1)*t^2)
      (QResolution.tight Y hy t)
    unfold QResolution.total QResolution.packet
    simp_rw [QResolution.form_one, QResolution.form]
    simp only [← Finset.sum_div]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith only [v]
  nlinarith only [hc,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]
