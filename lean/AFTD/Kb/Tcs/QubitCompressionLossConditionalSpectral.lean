import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossSecondColumnCubicBound
import AFTD.Kb.Tcs.QubitCompressionLossCommutingFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Weight

/-!
# qubit_compression_loss_conditional_spectral

Topic: quantum   Node: 947ed7ddded1

Provenance: helper lemma. OP-3544. Part of the conditional second-column argument for qubit_compression_loss_critical_dimension_uniform_gain, using arXiv:2612.14414 Eq. (3).

Let A be traceless Hermitian probes on n≥2 levels with trace analysis a contraction and S equal to the sum of their squares bounded above by 3I. Fix any positive semidefinite idempotent X of trace one and put M=(2n−3) times the sum of A_j X A_j. The stated bound for some two-frame depends on tr S, tr S², s=tr(SX), d equal to the summed squared trace coefficients of X, and tr M² and tr M³. Real parts are taken in the formula.
-/

namespace QSpectral
open Matrix Complex Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m : ℕ}
abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Fam (n m : ℕ) := Fin m → Sq n
def tr (A : Sq n) : ℝ := A.trace.re
lemma tr_eq (A : Sq n) : tr A = ∑ i, (A i i).re := by simp [tr,Matrix.trace]
lemma nn {A : Sq n} (h : A.PosSemidef) (i : Fin n) :
    0 ≤ (A i i).re := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).1
lemma square {A : Sq n} (h : A.IsHermitian) (i : Fin n) :
    ((A*A) i i).re = ∑ j, normSq (A i j) := by
  rw [Matrix.mul_apply,re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : conj (A i j)=A j i := congrFun (congrFun h.eq j) i
  rw [← e,Complex.mul_conj,ofReal_re]
lemma diag_square {A : Sq n} (h : A.IsHermitian) (i : Fin n) :
    (A i i).re^2 ≤ ((A^2) i i).re := by
  rw [sq A,square h]
  apply le_trans _ (single_le_sum (f:=fun j => normSq (A i j))
    (fun j _ => normSq_nonneg _) (mem_univ i))
  rw [normSq_apply]
  nlinarith [sq_nonneg (A i i).im]
lemma sq_le {A : Sq n} (h : A.IsHermitian) :
    (∑ i, ((A i i).re - 1)^2) ≤ tr (A^2) - 2*tr A + (n:ℝ) := by
  have e : (∑ _ : Fin n, (1:ℝ)) = n := by simp
  rw [tr_eq,tr_eq,← e,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [diag_square h i]

lemma tangent {A : Sq n} (h : A.PosSemidef) (i : Fin n) (r : ℝ) :
    0 ≤ ((A^3) i i).re - 2*r*((A^2) i i).re + r^2*(A i i).re := by
  let C := A - (r:ℂ) • (1 : Sq n)
  have e : Cᴴ * A * C = A^3 - (r:ℂ) • (A^2) - (r:ℂ) • (A^2) + (r:ℂ) • (r:ℂ) • A := by
    simp only [C,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      h.isHermitian.eq,star_def,conj_ofReal,sub_mul,mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,one_mul,mul_one,smul_sub,pow_succ,pow_zero]
    <;> abel
  have z := nn (h.conjTranspose_mul_mul_same C) i
  rw [e] at z
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,add_re,sub_re,mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero] at z
  linarith only [z]

lemma diag_cube {A : Sq n} (h : A.PosSemidef) (i : Fin n) :
    (A i i).re^3 ≤ ((A^3) i i).re := by
  linarith only [tangent h i (A i i).re,
    mul_le_mul_of_nonneg_left (diag_square h.isHermitian i) (nn h i)]

lemma arrow {A : Sq n} (h : A.PosSemidef) (x : Fin n)
    (ha : ∀ i j, i ≠ x → j ≠ x → i ≠ j → A i j=0) :
    tr (A^2) ≤ 2*((A^2) x x).re + (∑ i ∈ univ.erase x, (A i i).re^2) := by
  have e (i : Fin n) (ix : i ≠ x) :
      ((A^2) i i).re = (A i i).re^2 + normSq (A x i) := by
    rw [sq A,square h.isHermitian,← sum_erase_add _ _ (mem_univ x)]
    have v : conj (A i x)=A x i := congrFun (congrFun h.isHermitian.eq x) i
    rw [← v,normSq_conj,sum_eq_single i]
    · have t : conj (A i i)=A i i := congrFun (congrFun h.isHermitian.eq i) i
      have j := congrArg Complex.im t
      rw [conj_im] at j
      simp [normSq_apply,show (A i i).im=0 by linarith,pow_two]
    · intro j hj ji
      rw [ha i j ix (mem_erase.mp hj).1 ji.symm,normSq_zero]
    · simp [ix]
  rw [tr_eq,← sum_erase_add _ _ (mem_univ x),
      sum_congr rfl (fun i hi => e i (mem_erase.mp hi).1),sum_add_distrib]
  have v : (∑ i ∈ univ.erase x, normSq (A x i)) ≤ ((A^2) x x).re := by
    rw [sq A,square h.isHermitian]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => normSq_nonneg _
  linarith only [v]

lemma credit {A : Sq n} (h : A.PosSemidef) (x : Fin n)
    (ha : ∀ i j, i ≠ x → j ≠ x → i ≠ j → A i j=0) :
    tr (A^2) - 8192*(A x x).re - (5/8192)*tr (A^3) ≤
      (∑ i ∈ univ.erase x, (A i i).re^2) - (∑ i ∈ univ.erase x, (A i i).re^3)/2048 := by
  have z := tangent h x 8192
  have u : (∑ i ∈ univ.erase x, (A i i).re^3) ≤ tr (A^3) := by
    rw [tr_eq]
    refine le_trans (sum_le_sum fun i _ => diag_cube h i) ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => nn (h.pow 3) i
  have t : ((A^3) x x).re ≤ tr (A^3) := by
    rw [tr_eq]
    exact single_le_sum (fun i _ => nn (h.pow 3) i) (mem_univ x)
  linarith only [z,u,t,arrow h x ha]

def rot (U A : Sq n) := Uᴴ * A * U
def oneAt (x : Fin n) : Sq n := Matrix.diagonal (fun i => if i=x then 1 else 0)

lemma rotH {A : Sq n} (ha : A.IsHermitian) (U : Sq n) : (rot U A).IsHermitian := by
  exact Matrix.isHermitian_conjTranspose_mul_mul U ha

lemma rot_mul {U : Sq n} (hu : Uᴴ*U=1) (A B : Sq n) :
    rot U (A*B) = rot U A * rot U B := by
  have eu : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  unfold rot
  rw [Matrix.mul_assoc _ U,← Matrix.mul_assoc U,← Matrix.mul_assoc U,eu,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

lemma rot_trace {U : Sq n} (hu : Uᴴ*U=1) (A : Sq n) :
    (rot U A).trace=A.trace := by
  have eu : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  rw [rot,Matrix.trace_mul_cycle,eu,Matrix.one_mul]

lemma rot_tr {U : Sq n} (hu : Uᴴ*U=1) (A : Sq n) :
    tr (rot U A)=tr A := by rw [tr,tr,rot_trace hu]

lemma unique (d : Fin n → ℂ)
    (ht : (Matrix.diagonal d).trace=1)
    (hd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d) :
    ∃ x, Matrix.diagonal d = oneAt x := by
  have g (i) : d i=0 ∨ d i=1 := by
    have t := congrFun (congrFun hd i) i
    simp only [diagonal_mul_diagonal,diagonal_apply_eq] at t
    rw [← sub_eq_zero (a:=d i) (b:=1),← mul_eq_zero]
    rw [mul_sub,mul_one,t,sub_self]
  have s : ∑ i, d i=1 := by simpa using ht
  have e : ∃ i, d i ≠ 0 := by
    by_contra! h; simp [h] at s
  obtain ⟨x,hx⟩ := e
  have p := (g x).resolve_left hx
  refine ⟨x,congrArg Matrix.diagonal (funext fun i => ?_)⟩
  split_ifs with b
  · subst i; exact p
  have r : (∑ k ∈ univ.erase x, d k)=0 := by
    rw [← sum_erase_add _ _ (mem_univ x),p] at s
    exact add_right_cancel (s.trans (zero_add _).symm)
  apply (sum_eq_zero_iff_of_nonneg _).mp r i (mem_erase.mpr ⟨b,mem_univ _⟩)
  intro k _
  rcases g k with h|h <;> simp [h]

lemma basis (X G : Sq n) (hx : X.IsHermitian) (xi : X*X=X) (xt : X.trace=1)
    (hg : G.IsHermitian) :
    ∃ U : Sq n, Uᴴ*U=1 ∧ ∃ x : Fin n, rot U X=oneAt x ∧
        ∀ i j, i≠x → j≠x → i≠j → rot U G i j = 0 := by
  let Y := 1-X
  let B := Y*G*Y
  have hy : Yᴴ=Y := by simp [Y,hx.eq]
  have hb : B.IsHermitian := by
    change Bᴴ=B
    simp only [B,conjTranspose_mul,hy,hg.eq,Matrix.mul_assoc]
  have e : X*B=B*X := by
    have v : X*Y=0 := by simp [Y,mul_sub,xi]
    have u : Y*X=0 := by simp [Y,sub_mul,xi]
    rw [show B=Y*G*Y by rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,v,
      Matrix.mul_assoc (Y*G) Y X,u,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  let F : Fam n 2 := fun j => if j=0 then X else B
  have f : ∀ j, (F j).IsHermitian := by intro j; unfold F; split <;> assumption
  have c : ∀ i j, F i * F j = F j * F i := by
    intro i j
    unfold F
    split <;> split <;> first | rfl | exact e | exact e.symm
  obtain ⟨U,hu,d⟩ := in1920c_simdiag n F f c
  obtain ⟨a,ea⟩ := d 0
  obtain ⟨b,eb⟩ := d 1
  change rot U X=Matrix.diagonal a at ea
  change rot U B=Matrix.diagonal b at eb
  obtain ⟨x,h⟩ := unique a (by rw [← ea,rot_trace hu,xt]) (by rw [← ea,← rot_mul hu,xi])
  have r := ea.trans h
  refine ⟨U,hu,x,r,?_⟩
  have y : rot U Y = Matrix.diagonal (fun i => if i=x then 0 else 1) := by
    have z : rot U Y = 1-rot U X := by
      unfold Y rot
      rw [mul_sub,sub_mul,Matrix.mul_one,hu]
    rw [z,r,oneAt]
    ext i j
    by_cases ij : i=j
    · subst j; by_cases ix : i=x <;> simp [ix]
    simp [ij,Matrix.one_apply,Matrix.diagonal_apply]
  unfold B at eb
  rw [rot_mul hu,rot_mul hu,y] at eb
  intro i j ix jx ij
  have w := congrFun (congrFun eb i) j
  simpa [Matrix.diagonal_mul,Matrix.mul_diagonal,ix,jx,ij,Matrix.diagonal_apply] using w

def S (A : Fam n m) := ∑ j, A j * A j
def G (A : Fam n m) (X : Sq n) := ∑ j, A j * X * A j
def M (A : Fam n m) (X : Sq n) := ((2*(n:ℝ)-3:ℝ):ℂ) • G A X
def proj (A : Fam n m) := ∀ Y : Sq n, (∑ j, normSq (A j*Y).trace) ≤ tr (Yᴴ*Y)
def cap (A : Fam n m) := ((3:ℂ) • (1:Sq n)-S A).PosSemidef

lemma ps (A : Fam n m) (ha : ∀ j, (A j).IsHermitian) :
    (S A).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  simpa only [(ha i).eq] using Matrix.posSemidef_conjTranspose_mul_self (A i)

lemma pm (A : Fam n m) (ha : ∀ j, (A j).IsHermitian)
    (hn : 2 ≤ n) {X : Sq n} (hx : X.PosSemidef) : (M A X).PosSemidef := by
  have u : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine PosSemidef.smul (Matrix.posSemidef_sum _ fun i _ => ?_) ?_
  · simpa only [(ha i).eq] using hx.conjTranspose_mul_mul_same (A i)
  · exact Complex.nonneg_iff.mpr ⟨by rw [ofReal_re]; linarith,ofReal_im (2*(n:ℝ)-3)⟩

lemma rot_s (A : Fam n m) {U : Sq n} (hu : Uᴴ*U=1) :
    rot U (S A) = S (QAverage.act A U) := by
  unfold S
  rw [show rot U (∑ i, A i*A i) = ∑ i, rot U (A i*A i) by
        simp only [rot,Matrix.mul_sum,Matrix.sum_mul]]
  exact sum_congr rfl fun i _ => rot_mul hu _ _

lemma rot_m (A : Fam n m) {U : Sq n} (hu : Uᴴ*U=1) (X : Sq n) :
    rot U (M A X) = M (QAverage.act A U) (rot U X) := by
  have z : rot U (G A X) = G (QAverage.act A U) (rot U X) := by
    unfold G
    rw [show rot U (∑ j, A j*X*A j) = ∑ j, rot U (A j*X*A j) by
        simp only [rot,Matrix.mul_sum,Matrix.sum_mul]]
    refine sum_congr rfl fun i _ => ?_
    rw [rot_mul hu,rot_mul hu]
    rfl
  change Uᴴ * (_ • G A X) * U = _
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (((2*(n:ℝ)-3:ℝ):ℂ) • ·) z

lemma rot_p (A : Fam n m) (b : proj A) {U : Sq n} (hu : Uᴴ*U=1) :
    proj (QAverage.act A U) := by
  intro Y
  have v : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have f : rot U (U*Y*Uᴴ)=Y := by
    unfold rot
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have e (j) : (A j*(U*Y*Uᴴ)).trace = (QAverage.act A U j * Y).trace := by
    rw [← rot_trace hu,rot_mul hu,f]
    rfl
  have t := b (U*Y*Uᴴ)
  have k : (U*Y*Uᴴ)ᴴ*(U*Y*Uᴴ) = U*(Yᴴ*Y)*Uᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  simp only [e,k] at t
  rw [show tr (U*(Yᴴ*Y)*Uᴴ) = tr (Yᴴ*Y) by
    rw [tr,tr,Matrix.trace_mul_cycle,hu,Matrix.one_mul]] at t
  exact t

lemma diag_p (A : Fam n m) (b : proj A) (h : Fin n → ℝ) :
    (∑ j, normSq (∑ i, (h i:ℂ)*A j i i)) ≤ ∑ i, h i^2 := by
  specialize b (Matrix.diagonal fun i => (h i:ℂ))
  simpa [tr,Matrix.trace,Matrix.mul_diagonal,Matrix.diagonal_apply,
    Complex.mul_re,Complex.re_sum,mul_comm,pow_two] using b

lemma rot_cap (A : Fam n m) (c : cap A) {U : Sq n} (hu : Uᴴ*U=1) :
    cap (QAverage.act A U) := by
  have e := Matrix.PosSemidef.conjTranspose_mul_mul_same c U
  unfold cap
  rw [← rot_s A hu]
  simpa only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu,rot] using e

lemma weight (A : Fam n m) (h : ∀ j, (A j).IsHermitian) (i) :
    (S A i i).re = ∑ k, ∑ j, normSq (A j i k) := by
  simp only [S,Matrix.sum_apply,re_sum,square (h _)]
  rw [sum_comm]

lemma above (A : Fam n m) (c : cap A) (i) : (S A i i).re ≤ 3 := by
  have e := nn c i
  simpa using e

lemma pivot (A : Sq n) (x : Fin n) : (A*oneAt x).trace = A x x := by
  simp [oneAt,Matrix.trace,Matrix.mul_diagonal,mul_ite]

lemma gram (A : Fam n m) (h : ∀ j, (A j).IsHermitian) (x i : Fin n) :
    (G A (oneAt x) i i).re = ∑ j, normSq (A j i x) := by
  simp only [G,Matrix.sum_apply,re_sum]
  refine sum_congr rfl fun j _ => ?_
  have v : conj (A j i x)=A j x i := congrFun (congrFun (h j).eq x) i
  simp [oneAt,Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,ite_mul,← v,Complex.mul_conj]

lemma middle (A : Fam n m) (h : ∀ j, (A j).IsHermitian) (x i : Fin n) :
    (M A (oneAt x) i i).re = (2*(n:ℝ)-3)*∑ j, normSq (A j i x) := by
  simp only [M,Matrix.smul_apply,smul_eq_mul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,gram A h]

lemma trace_m (A : Fam n m) (X : Sq n) :
    tr (M A X) = (2*(n:ℝ)-3)*tr (S A * X) := by
  have e : (G A X).trace = (S A * X).trace := by
    simp only [G,S,Matrix.sum_mul,Matrix.trace_sum]
    exact sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
  simp only [tr,M,Matrix.trace_smul,e,smul_eq_mul,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero]

def dVal (A : Fam n m) (X : Sq n) := ∑ j, normSq (A j*X).trace

def limit (r t a s d q z : ℝ) :=
  2048*(t+(4*r-6)*s+(r^2-4*r+5)*d) + 2*(a-2*t+r) + 2*r^2*d -
    (1-4/2048)*(q - 8192*((2*r-3)*d) - (5/8192)*z - ((2*r-3)*s)^2/(r-1))

lemma standard (A : Fam n m) (hn : 2≤n) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace=0) (b : proj A) (c : cap A)
    (x : Fin n) (hm : (M A (oneAt x)).PosSemidef)
    (u : ∀ i j, i≠x → j≠x → i≠j → M A (oneAt x) i j=0) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ*Q=1 ∧
      2048 * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q) ≤
        limit n (tr (S A)) (tr (S A ^ 2)) (tr (S A * oneAt x)) (dVal A (oneAt x))
          (tr (M A (oneAt x) ^ 2)) (tr (M A (oneAt x) ^ 3)) := by
  let e := fun i k => ∑ j, normSq (A j i k)
  let w := fun i => (S A i i).re
  let y := fun i => (M A (oneAt x) i i).re
  have d : dVal A (oneAt x)=e x x := by simp only [dVal,pivot,e]
  have s : tr (S A * oneAt x) = w x := by rw [tr,pivot]
  have z : (∑ i, y i) = (2*(n:ℝ)-3)*w x := by
    rw [← s,← trace_m,tr_eq]
  have t : (∑ i, w i) = tr (S A) := (tr_eq _).symm
  obtain ⟨Q,hq,f⟩ := qubit_compression_loss_second_column_cubic_bound A ha ht hn
    e (fun _ _ => rfl) w (weight A ha) (above A c) (diag_p A b) x y (middle A ha x) 2048 (by norm_num)
  rw [z,t] at f
  have v := credit hm x u
  rw [middle A ha x x] at v
  change _ - 8192*((2*(n:ℝ)-3)* e x x) - _ ≤
    (∑ i ∈ univ.erase x, y i^2) - (∑ i ∈ univ.erase x, y i^3)/2048 at v
  have k : (∑ i, (w i - 1)^2) ≤ tr (S A^2) - 2*tr (S A) + (n:ℝ) :=
    sq_le (ps A ha).isHermitian
  refine ⟨Q,hq,?_⟩
  rw [s,d,limit]
  linarith only [v,f,k]

lemma spectral (A : Fam n m) (hn : 2≤n) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace=0) (b : proj A) (c : cap A)
    (X : Sq n) (hx : X.PosSemidef) (xi : X*X=X) (xt : X.trace=1) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ*Q=1 ∧
      2048 * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q) ≤
        limit n (tr (S A)) (tr (S A ^ 2)) (tr (S A * X)) (dVal A X)
          (tr (M A X ^ 2)) (tr (M A X ^ 3)) := by
  have h := pm A ha hn hx
  obtain ⟨U,hu,x,hx',off⟩ := basis X (M A X) hx.isHermitian xi xt h.isHermitian
  let B := QAverage.act A U
  have e : rot U (M A X) = M B (oneAt x) := by rw [rot_m A hu,hx']
  rw [e] at off
  have t : (M B (oneAt x)).PosSemidef := by
    rw [← e]; exact h.conjTranspose_mul_mul_same U
  obtain ⟨Q,q,g⟩ := standard B hn (fun j => rotH (ha j) U)
    (fun j => (rot_trace hu (A j)).trans (ht j)) (rot_p A b hu) (rot_cap A c hu) x t off
  obtain ⟨f,l⟩ := QAverage.liftQ A U hu Q q
  refine ⟨U*Q,f,?_⟩
  have d : dVal B (oneAt x)=dVal A X := by
    refine sum_congr rfl fun j _ => ?_
    change normSq (rot U (A j) * oneAt x).trace=_
    rw [← hx',← rot_mul hu,rot_trace hu]
  have sqr (Y : Sq n) : tr (rot U Y ^ 2) = tr (Y^2) := by
    rw [sq,sq,← rot_mul hu,rot_tr hu]
  have cube (Y : Sq n) : tr (rot U Y ^ 3) = tr (Y^3) := by
    simp only [pow_succ,pow_zero,Matrix.one_mul,← rot_mul hu,rot_tr hu]
  have s : S B=rot U (S A) := (rot_s A hu).symm
  rw [d,s,← e,← hx',sqr,sqr,cube,← rot_mul hu,rot_tr hu,rot_tr hu] at g
  rw [l]
  exact g
end
end QSpectral

open scoped ComplexOrder in
theorem qubit_compression_loss_conditional_spectral {n m : ℕ} (hn : 2≤n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ j, (A j).IsHermitian)
    (ht : ∀ j, (A j).trace=0)
    (hb : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      (∑ j, Complex.normSq (A j*Y).trace) ≤ (Y.conjTranspose*Y).trace.re)
    (S : Matrix (Fin n) (Fin n) ℂ) (hs : S = ∑ j, A j * A j)
    (hc : ((3:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)-S).PosSemidef)
    (X : Matrix (Fin n) (Fin n) ℂ) (hx : X.PosSemidef) (xi : X*X=X) (xt : X.trace=1)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (he : M = ((2*(n:ℝ)-3:ℝ):ℂ) • ∑ j, A j * X * A j)
    (s d : ℝ) (es : s = (S*X).trace.re) (ed : d = ∑ j, Complex.normSq (A j*X).trace) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q=1 ∧
      2048 * (2*((n:ℝ)-1)^2 * qubit_compression_loss A Q) ≤
      2048*(S.trace.re+(4*(n:ℝ)-6)*s+((n:ℝ)^2-4*(n:ℝ)+5)*d) +
      2*((S^2).trace.re-2*S.trace.re+(n:ℝ)) + 2*(n:ℝ)^2*d -
      (1-4/2048)*((M^2).trace.re - 8192*((2*(n:ℝ)-3)*d) -
        (5/8192)*(M^3).trace.re - ((2*(n:ℝ)-3)*s)^2/((n:ℝ)-1)) := by
  subst S M s d
  exact QSpectral.spectral A hn ha ht hb hc X hx xi xt
