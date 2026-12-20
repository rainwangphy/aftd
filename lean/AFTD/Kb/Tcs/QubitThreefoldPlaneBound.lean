import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitDiagonalCompressionDeterminant
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant

/-!
# qubit_threefold_plane_bound

Topic: quantum   Node: db10d0fc7383

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

Let j,c,r be real with 4j²=3, c,r positive, r² at least one and c=r(1−c²). For a three by two complex isometry Q with cyclic two-row minors g0,g1,g2, the mean of the three moduli of g0 minus c times the directional forms g1, −g1/2−j g2 and −g1/2+j g2 is at most one. If the two matrices AA r and BB r both compress to diagonal matrices on Q, the bound tightens to sqrt(r²/(1+r²)).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace TrineRead
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
lemma graphIneq (r x y m a b c d : ℝ) (h : x^2+y^2=1)
    (ea : x-m=2*r*x*a + m*(a^2+c^2))
    (eb : -x-m= -2*r*y*b + m*(b^2+d^2))
    (ec : y=r*(x*b-y*a) + m*(a*b+c*d))
    (ed : 0=r*(x*d+y*c) + m*(a*d-b*c)) :
    1 ≤ r^2 * (a^2+b^2) := by
  let s := a^2+b^2+c^2+d^2
  have e : 2*r*(x*a-y*b) = -m*(2+s) := by
    unfold s
    linear_combination -ea - eb
  have f : m^2-1 = -r^2*(x*b+y*a)^2 - m^2*(a*d-b*c)^2 := by
    have t : (x-m)*(-x-m)-y*y = m^2-1 := by linear_combination -h
    rw [← t,ea,eb]
    conv_lhs => rhs;rw [ec]
    linear_combination -2*m*(a*d-b*c)*ed
  have g : 4*r^2*(a^2+b^2) = 4+m^2*(4*s+s^2-4*(a*d-b*c)^2) := by
    have j := congrArg (fun t : ℝ => t^2) e
    linear_combination j - 4*r^2*(a^2+b^2)*h + 4*f
  have u : 0 ≤ 4*s+s^2-4*(a*d-b*c)^2 := by
    have l : 0 ≤ s-2*(a*d-b*c) := by
      unfold s;nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
    have p : 0 ≤ s+2*(a*d-b*c) := by
      unfold s;nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
    nlinarith [mul_nonneg l p]
  nlinarith only [g,mul_nonneg (sq_nonneg m) u]

def AA (r : ℝ) : Three := !![1,0,(r:ℂ); 0,-1,0; (r:ℂ),0,0]
def BB (r : ℝ) : Three := !![0,1,0; 1,0,-(r:ℂ); 0,-(r:ℂ),0]
def gr (z w : ℂ) : Pair := !![1,0;0,1;-z,-w]
def g0 (Q : Pair) := ReadCut.minor Q 0 1
def g1 (Q : Pair) := ReadCut.minor Q 1 2
def g2 (Q : Pair) := ReadCut.minor Q 2 0

lemma graphReal (r x y m : ℝ) (h : x^2+y^2=1) (z w : ℂ)
    (e : (gr z w)ᴴ * (combo (AA r) (BB r) x y - (m:ℂ) • (1:Three)) * gr z w = 0) :
    1 ≤ r^2 * (z.re^2+w.re^2) := by
  have ee (i j : Fin 2) := congrArg (fun M => M i j) e
  have a := congrArg Complex.re (ee 0 0)
  have b := congrArg Complex.re (ee 1 1)
  have c := congrArg Complex.re (ee 0 1)
  have d := congrArg Complex.im (ee 0 1)
  simp [gr,combo,AA,BB,Matrix.mul_apply,Fin.sum_univ_three,
    Complex.mul_re,Complex.mul_im] at a b c d
  refine graphIneq r x y m z.re w.re z.im w.im h ?_ ?_ ?_ ?_
  · linear_combination a
  · linear_combination b
  · linear_combination c
  · linear_combination d

lemma graphPull (Q : Pair) (T : Three) (h : Qᴴ * T * Q = 0) (hg : g0 Q ≠ 0) :
    let G := gr (g1 Q / g0 Q) (g2 Q / g0 Q)
    Gᴴ * T * G = 0 := by
  let R : Two := !![Q 1 1/g0 Q,-Q 0 1/g0 Q;-Q 1 0/g0 Q,Q 0 0/g0 Q]
  have e : gr (g1 Q / g0 Q) (g2 Q / g0 Q) = Q * R := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [gr,R,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp <;> simp only [g0,g1,g2,ReadCut.minor] <;> ring
  dsimp only
  rw [e,conjTranspose_mul]
  calc
    _ = Rᴴ * (Qᴴ * T * Q) * R := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [h,Matrix.mul_zero,Matrix.zero_mul]

lemma circleChoice (a b : ℝ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ x*a+y*b=0 := by
  by_cases e : a^2+b^2=0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg b]⟩
  let c := Real.sqrt (a^2+b^2)
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm e))
  refine ⟨b/c, -a/c,?_,?_⟩
  · field_simp
    rw [show c^2 = _ from Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)]
    ring
  · field_simp; ring

lemma scalar (Q : Pair) (hQ : Q.Isometry) (A B : Three) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (za : (Qᴴ * A * Q) 0 1 = 0) (zb : (Qᴴ * B * Q) 0 1 = 0) :
    ∃ x y m : ℝ, x^2+y^2=1 ∧ Qᴴ * (combo A B x y - (m:ℂ) • (1:Three)) * Q = 0 := by
  have f (M : Three) (hm : M.IsHermitian) : (Qᴴ * M * Q).IsHermitian := by
    simp only [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,hm.eq,Matrix.mul_assoc]
  let C := Qᴴ * A * Q
  let D := Qᴴ * B * Q
  obtain ⟨x,y,h,e⟩ := circleChoice ((C 0 0).re-(C 1 1).re) ((D 0 0).re-(D 1 1).re)
  let K := Qᴴ * combo A B x y * Q
  have k : K.IsHermitian := f _ (comboHerm A B ha hb x y)
  have kt : K = (x:ℂ) • C + (y:ℂ) • D := by
    simp only [K,combo,C,D,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hz : K 0 1 = 0 := by simp [kt,C,D,za,zb]
  have hu : K 1 0 = 0 := by rw [← k.apply 1 0,hz,star_zero]
  have hd (i : Fin 2) : ((K i i).re : ℂ) = K i i := by
    have t := congrArg Complex.im (k.apply i i)
    simp only [Complex.star_def,Complex.conj_im] at t
    exact Complex.ext rfl (by simp;linarith)
  have he : (K 0 0).re = (K 1 1).re := by
    simp only [kt,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,
      Complex.re_ofReal_mul]
    linarith
  refine ⟨x,y,(K 0 0).re,h,?_⟩
  change Qᴴ * Q = 1 at hQ
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hQ,sub_eq_zero]
  change K = _
  have hj : K 0 0 = K 1 1 := (hd 0).symm.trans ((congrArg Complex.ofReal he).trans (hd 1))
  rw [hd]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [hz,hu,hj]

lemma realMass (r : ℝ) (Q : Pair) (hQ : Q.Isometry) (hg : g0 Q ≠ 0)
    (za : (Qᴴ * AA r * Q) 0 1 = 0) (zb : (Qᴴ * BB r * Q) 0 1 = 0) :
    1 ≤ r^2 * ((g1 Q / g0 Q).re^2 + (g2 Q / g0 Q).re^2) := by
  have a : (AA r).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j : 1;fin_cases i <;> fin_cases j <;> simp [AA]
  have b : (BB r).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j : 1;fin_cases i <;> fin_cases j <;> simp [BB]
  obtain ⟨x,y,m,h,e⟩ := scalar Q hQ _ _ a b za zb
  exact graphReal r x y m h _ _ (graphPull _ _ e hg)

lemma minorsNorm (Q : Pair) (hQ : Q.Isometry) :
    ‖g0 Q‖^2+‖g1 Q‖^2+‖g2 Q‖^2 = 1 := by
  have t := qubit_diagonal_compression_determinant (fun _ => 1) Q
  change Qᴴ * Q = 1 at hQ
  simp only [Complex.ofReal_one,diagonal_one,Matrix.mul_one,hQ,Matrix.det_one,Complex.one_re,
    Fin.sum_univ_three,one_mul] at t
  have k (i j : Fin 3) :
      Complex.normSq (Q i 0 * Q j 1 - Q i 1 * Q j 0) =
      Complex.normSq (Q j 0 * Q i 1 - Q j 1 * Q i 0) := by
    rw [show Q i 0 * Q j 1 - Q i 1 * Q j 0 = -(Q j 0 * Q i 1 - Q j 1 * Q i 0) by ring,
      Complex.normSq_neg]
  have d (i : Fin 3) : Q i 0 * Q i 1 - Q i 1 * Q i 0 = 0 := by ring
  rw [k 1 0,k 2 1,k 0 2,d,d,d] at t
  simp only [Complex.normSq_zero] at t
  simp only [g0,g1,g2,ReadCut.minor,Complex.sq_norm]
  linarith

lemma fit (r : ℝ) (hr : 0 < r) (g u v : ℂ)
    (h : ‖g‖^2+‖u‖^2+‖v‖^2=1)
    (a : g ≠ 0 → 1 ≤ r^2 * ((u/g).re^2+(v/g).re^2)) :
    ∃ x y : ℝ, r^2*(x^2+y^2) ≤ 1 ∧
      ‖g‖^2 * (1 + 1/r^2) + ‖u-(x:ℂ)*g‖^2 + ‖v-(y:ℂ)*g‖^2 ≤ 1 := by
  by_cases hg : g = 0
  · exact ⟨0,0,by simp,by simpa [hg] using le_of_eq h⟩
  let b := (u/g).re
  let d := (v/g).re
  let s := Real.sqrt (b^2+d^2)
  have ss : s^2 = b^2+d^2 := Real.sq_sqrt (by positivity)
  have m : 1 ≤ r*s := by
    have sn : 0 ≤ s := Real.sqrt_nonneg _
    have e : 1 ≤ (r*s)^2 := by rw [mul_pow,ss];exact a hg
    nlinarith [mul_nonneg hr.le sn]
  have sp : 0 < s := pos_of_mul_pos_right (by linarith : 0 < r*s) hr.le
  let x := b/(r*s)
  let y := d/(r*s)
  have e : x^2+y^2=1/r^2 := by
    unfold x y
    field_simp
    linarith
  have c : x^2+y^2 ≤ x*(u/g).re+y*(v/g).re := by
    rw [e]
    change 1/r^2 ≤ x*b+y*d
    unfold x y
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right m sp.le,congrArg (fun v : ℝ => r*v) ss]
  have f (w : ℂ) (t : ℝ) :
      ‖w-(t:ℂ)*g‖^2 = ‖w‖^2 + ‖g‖^2*(t^2-2*t*(w/g).re) := by
    rw [show w-(t:ℂ)*g = (w/g-(t:ℂ))*g by rw [sub_mul,div_mul_cancel₀ _ hg]]
    conv_rhs => lhs;rw [← div_mul_cancel₀ w hg]
    rw [norm_mul,norm_mul,mul_pow,mul_pow]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  refine ⟨x,y,by rw [e];field_simp;exact le_rfl,?_⟩
  rw [f,f,← e]
  nlinarith only [h,mul_le_mul_of_nonneg_left c (sq_nonneg ‖g‖)]

def dir (j : ℝ) (u v : ℂ) (i : Fin 3) : ℂ :=
  ![u, -u/2-(j:ℂ)*v, -u/2+(j:ℂ)*v] i

lemma sumDir (j : ℝ) (u v : ℂ) : ∑ i, dir j u v i = 0 := by
  simp [dir,Fin.sum_univ_three]
  ring
lemma sumDir2 (j : ℝ) (hj : 4*j^2=3) (u v : ℂ) :
    ∑ i, ‖dir j u v i‖^2 = 3/2 * (‖u‖^2+‖v‖^2) := by
  simp [dir,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  linear_combination (v.re^2+v.im^2)/2 * hj

lemma dirBound (j x y : ℝ) (hj : 4*j^2=3) (i : Fin 3) :
    (dir j x y i).re ^ 2 ≤ x^2+y^2 := by
  fin_cases i <;> simp [dir]
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg (j*x-y/2),congrArg (fun a : ℝ => a*(x^2+y^2)) hj]
  · nlinarith [sq_nonneg (j*x+y/2),congrArg (fun a : ℝ => a*(x^2+y^2)) hj]

lemma tangent (c p L : ℝ) (hc : 0 < c) (hp : c^2 ≤ p) (g w : ℂ) :
    2 * L * ‖(p:ℂ)*g-(c:ℂ)*w‖ ≤
      p*(L^2+‖g‖^2) - 2*c*(conj g*w).re + ‖w‖^2 := by
  have q : ‖(p:ℂ)*g-(c:ℂ)*w‖^2 =
      p^2*‖g‖^2 - 2*c*p*(conj g*w).re + c^2*‖w‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  apply le_of_mul_le_mul_left _ ((pow_pos hc 2).trans_le hp)
  nlinarith only [q,sq_nonneg (p*L-‖(p:ℂ)*g-(c:ℂ)*w‖),mul_le_mul_of_nonneg_right hp
    (sq_nonneg ‖w‖)]

def average (j c : ℝ) (g u v : ℂ) := (∑ i, ‖g-(c:ℂ)*dir j u v i‖)/3

lemma averageLe (j c r : ℝ) (hj : 4*j^2=3) (hc : 0 < c) (hr : 0 < r)
    (rel : c = r*(1-c^2)) (x y : ℝ) (hxy : r^2*(x^2+y^2) ≤ 1) (g u v : ℂ) :
    (average j c g u v)^2 ≤ ‖g‖^2 + (‖u-(x:ℂ)*g‖^2 + ‖v-(y:ℂ)*g‖^2)/2 := by
  let L := average j c g u v
  let p := fun i => 1-c*(dir j x y i).re
  let w := dir j (u-(x:ℂ)*g) (v-(y:ℂ)*g)
  have hp (i : Fin 3) : c^2 ≤ p i := by
    have l := mul_le_mul_of_nonneg_left (dirBound j x y hj i) (sq_nonneg r)
    have b : r * (dir j x y i).re ≤ 1 := by
      nlinarith [show (r*(dir j x y i).re)^2 ≤ 1 from (mul_pow _ _ _).trans_le (l.trans hxy)]
    have a : 0 ≤ 1-c^2 := (pos_of_mul_pos_right (hc.trans_eq rel) hr.le).le
    unfold p
    nlinarith only [mul_le_mul_of_nonneg_right b a,
      congrArg (fun t => t*(dir j x y i).re) rel]
  have eq (i : Fin 3) : (p i:ℂ)*g-(c:ℂ)*w i = g-(c:ℂ)*dir j u v i := by
    fin_cases i <;> simp [p,w,dir] <;> ring
  have sp : ∑ i, p i = 3 := by simp [p,← Finset.mul_sum,← Complex.re_sum,sumDir]
  have sw : ∑ i, 2*c*(conj g*w i).re = 0 := by
    rw [← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum]
    simp [w,sumDir]
  have z := Finset.sum_le_sum (s:=univ) (fun i _ => tangent c (p i) L hc (hp i) g (w i))
  simp only [eq,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,sp,sw] at z
  rw [show ∑ i, ‖w i‖^2 = _ from sumDir2 j hj _ _] at z
  unfold L average at *
  nlinarith only [z]

end
end TrineRead
open TrineRead

theorem qubit_threefold_plane_bound (j c r : ℝ) (hj : 4*j^2=3) (hc : 0 < c) (hr : 0 < r)
    (h1 : 1 ≤ r^2) (rel : c = r*(1-c^2))
    (Q : Pair) (hQ : Q.Isometry) (b : Bool)
    (hd : b = true → (Qᴴ * AA r * Q) 0 1 = 0 ∧ (Qᴴ * BB r * Q) 0 1 = 0) :
    average j c (g0 Q) (g1 Q) (g2 Q) ≤
      if b then Real.sqrt (r^2 / (1+r^2)) else 1 := by
  have h := minorsNorm Q hQ
  cases b
  · have hu := averageLe j c r hj hc hr rel 0 0 (by simp) (g0 Q) (g1 Q) (g2 Q)
    simp only [Complex.ofReal_zero,zero_mul,sub_zero] at hu
    simp only [Bool.false_eq_true,ite_false]
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith [sq_nonneg ‖g1 Q‖,sq_nonneg ‖g2 Q‖]
  · obtain ⟨x,y,e,m⟩ := fit r hr _ _ _ h
      (fun hg => realMass r Q hQ hg (hd rfl).1 (hd rfl).2)
    have u := averageLe j c r hj hc hr rel x y e (g0 Q) (g1 Q) (g2 Q)
    have t : 1+1/r^2 ≤ 2 := by
      have : 1/r^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have a := mul_le_mul_of_nonneg_right t
      (show 0 ≤ ‖g1 Q-(x:ℂ)*g0 Q‖^2 + ‖g2 Q-(y:ℂ)*g0 Q‖^2 by positivity)
    have w : (average j c (g0 Q) (g1 Q) (g2 Q))^2 * (1+1/r^2) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ 1+1/r^2 by positivity),a,m]
    simp only [ite_true]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),show r^2/(1+r^2)=1/(1+1/r^2) by field_simp;ring]
    exact (le_div_iff₀ (by positivity)).mpr w
