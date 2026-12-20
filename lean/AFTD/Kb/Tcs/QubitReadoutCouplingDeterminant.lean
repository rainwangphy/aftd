import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.RCLikeInstOrderClosed

/-!
# qubit_readout_coupling_determinant

Topic: quantum   Node: f6560e5aeb9b

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. General three-outcome measurements can fail to have a perfectly correctable code.

Let E be a three-outcome POVM on complex three-space. Each E i is in the complex linear span of I and two Hermitian matrices A,B. In zero-based coordinates assume the leading two by two blocks of A and B are respectively [[1,0],[0,-1]] and [[0,1],[1,0]]. Suppose the first two coordinates attain the free coherence, meaning that the sum over i of the square roots of the real parts of the determinants of the leading two by two blocks of E i equals qubit_measurement_coherence E false. For any real δ > 0, if Re(A₀₂) Re(B₁₂) − Re(B₀₂) Re(A₁₂) ≤ −δ, then sqrt(δ/(1+δ)) times qubit_measurement_coherence E false is at most qubit_measurement_coherence E true.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset
namespace PencilRead
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
lemma betweenZero (f : ℝ → ℝ) (h : Continuous f) (u v : ℝ) (a : u ≤ v)
    (b : f u * f v ≤ 0) : ∃ t ∈ Set.Icc u v, f t = 0 := by
  rcases mul_nonpos_iff.mp b with h'|h'
  · exact intermediate_value_Icc' a h.continuousOn ⟨h'.2,h'.1⟩
  · exact intermediate_value_Icc a h.continuousOn ⟨h'.1,h'.2⟩

def ort (a b c d x y : ℝ) : ℝ :=
  (a*x+b*y)*(a*(-y)+b*x) + (c*x+d*y)*(c*(-y)+d*x)

lemma pickMajor (a b c d : ℝ) (h : 0 < b*c-a*d) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ ort a b c d x y = 0 ∧ b*c-a*d ≤ (a*x+b*y)^2+(c*x+d*y)^2 := by
  let f := fun t => ort a b c d (sx t) (sy t)
  have hc : Continuous f := by unfold f ort sx sy; fun_prop
  have hm : f 1 = -(f 0) := by simp [f,ort,sx,sy];ring
  obtain ⟨t,ht,g⟩ := betweenZero f hc 0 1 zero_le_one
    (by rw [hm]; nlinarith [sq_nonneg (f 0)])
  let x := sx t
  let y := sy t
  have hs : x^2+y^2=1 := (circle t ht).2.2
  change ort a b c d x y = 0 at g
  by_cases v : b*c-a*d ≤ (a*x+b*y)^2+(c*x+d*y)^2
  · exact ⟨x,y,hs,g,v⟩
  refine ⟨-y,x,by nlinarith,?_,?_⟩
  · unfold ort at *
    linear_combination -g
  have e : (a*(-y)+b*x)*(c*x+d*y) - (c*(-y)+d*x)*(a*x+b*y) = b*c-a*d := by
    linear_combination (b*c-a*d)*hs
  by_contra! k
  push Not at v
  have p := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos v k.le
    (by positivity : 0 ≤ (a*x+b*y)^2 + (c*x+d*y)^2) h
  have w : (b*c-a*d)^2 ≤ ((a*x+b*y)^2+(c*x+d*y)^2) *
      ((a*(-y)+b*x)^2 + (c*(-y)+d*x)^2) := by
    rw [← e]
    have m := sq_nonneg (ort a b c d x y)
    unfold ort at m
    nlinarith only [m]
  nlinarith only [w,p]

def bal (x y u v : ℝ) := x*(u^2-v^2)+2*y*u*v

lemma pickRay (x y u v r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ bal (x-r*t*y) (y+r*t*x) (r*u+t*v) (r*v-t*u) = 0 := by
  let f := fun t => bal (x-r*t*y) (y+r*t*x) (r*u+t*v) (r*v-t*u)
  have h : Continuous f := by unfold f bal;fun_prop
  have g : r^2 * (f 0 * f (-1) + f 0 * f 1) = -2*(1+r^2)*(f 0)^2 := by
    unfold f bal
    ring
  have e : f 0 * f (-1) + f 0 * f 1 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < r^2 by positivity)
    rw [g]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg r]) (sq_nonneg _)
  rcases le_or_gt (f (-1)*f 0) 0 with a|a
  · obtain ⟨t,ht,k⟩ := betweenZero f h (-1) 0 (by norm_num) a
    exact ⟨t,ht.1,by linarith [ht.2],k⟩
  obtain ⟨t,ht,k⟩ := betweenZero f h 0 1 zero_le_one (by linarith)
  exact ⟨t,by linarith [ht.1],ht.2,k⟩

lemma balanced (a b c d : ℝ) (h : 0 < b*c-a*d) :
    ∃ X Y : ℝ, X^2+Y^2=1 ∧ b*c-a*d ≤ (a*X+b*Y)^2+(c*X+d*Y)^2 ∧
      bal X Y (a*X+b*Y) (c*X+d*Y) = 0 := by
  let D := b*c-a*d
  have hp : 0 < D := h
  obtain ⟨x,y,hs,g,v⟩ := pickMajor a b c d hp
  let u := a*x+b*y
  let w := c*x+d*y
  let r := Real.sqrt ((u^2+w^2)/D)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact (one_le_div hp).mpr v)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have he : r^2 * D = u^2+w^2 := by
    rw [show r^2=(u^2+w^2)/D from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  let p := a*(-y)+b*x
  let q := c*(-y)+d*x
  change u*p + w*q = 0 at g
  have e : p*w-q*u=D := by
    unfold p w q u D
    linear_combination (b*c-a*d)*hs
  have rp : r^2 * p = w := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination p*he + u*g + w*e
  have rq : r^2 * q = -u := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination q*he + w*g - u*e
  obtain ⟨t,ht,ht',z⟩ := pickRay x y u w r hr'
  let s := Real.sqrt (1+r^2*t^2)
  have sp : 0 < s := by unfold s; positivity
  have ss : s^2 = 1+r^2*t^2 := Real.sq_sqrt (by positivity)
  let X := (x-r*t*y)/s
  let Y := (y+r*t*x)/s
  have l : a*X+b*Y=(r*u+t*w)/(r*s) := by
    unfold X Y
    field_simp
    unfold p at rp
    unfold u
    linear_combination t*rp
  have m : c*X+d*Y=(r*w-t*u)/(r*s) := by
    unfold X Y
    field_simp
    unfold q at rq
    unfold w
    linear_combination t*rq
  refine ⟨X,Y,?_,?_,?_⟩
  · unfold X Y
    field_simp
    linear_combination (1+r^2*t^2)*hs - ss
  · rw [l,m]
    change D ≤ _
    field_simp
    have hq : 0 ≤ r^2 * D * (r^2-1)*(1-t^2) := by
      have : 0 ≤ r^2 - 1 := by nlinarith
      have : 0 ≤ 1 - t^2 := by nlinarith
      positivity
    linear_combination hq + (r^2+t^2)*he + r^2*D*ss
  · rw [l,m]
    unfold X Y bal
    unfold bal at z
    field_simp
    linear_combination z

lemma halfAngle (x y : ℝ) (hs : x^2+y^2=1) :
    ∃ p q : ℝ, p^2+q^2=1 ∧ p^2-q^2=x ∧ 2*p*q=y := by
  by_cases h : x = -1
  · exact ⟨0,1,by norm_num,by linarith,by nlinarith⟩
  have hp : 0 < (1+x)/2 := by
    have : -1 ≤ x := by nlinarith [sq_nonneg y]
    linarith [lt_of_le_of_ne this (Ne.symm h)]
  let p := Real.sqrt ((1+x)/2)
  let q := y/(2*p)
  have p0 : 0 < p := Real.sqrt_pos.mpr hp
  have sp : p^2 = (1+x)/2 := Real.sq_sqrt hp.le
  have sq : q^2 = (1-x)/2 := by
    unfold q
    field_simp
    nlinarith [congrArg (fun t => t*(1-x)) sp]
  exact ⟨p,q,by linarith,by linarith,mul_div_cancel₀ _ (by positivity)⟩

lemma signs (p q u v k : ℝ) (hk : 0 < k) (hp : p^2+q^2=1)
    (h : 2*k^2 ≤ u^2+v^2) (g : bal (p^2-q^2) (2*p*q) u v = 0) :
    ∃ r s : ℝ, r^2 = 1 ∧ s^2 = 1 ∧ k ≤ r*(p*u+q*v) ∧ k ≤ s*(p*v-q*u) := by
  have e : (p*u+q*v)^2 + (p*v-q*u)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2)*hp
  have w : (p*u+q*v)^2 = (p*v-q*u)^2 := by unfold bal at g;linear_combination g
  have a (x : ℝ) (hx : k^2 ≤ x^2) : ∃ r : ℝ, r^2=1 ∧ k ≤ r*x := by
    rcases le_or_gt x 0 with z|z
    · exact ⟨-1,by norm_num,by nlinarith⟩
    · exact ⟨1,by norm_num,by nlinarith⟩
  obtain ⟨r,b,c⟩ := a (p*u+q*v) (by linarith)
  obtain ⟨s,d,f⟩ := a (p*v-q*u) (by linarith)
  exact ⟨r,s,b,d,c,f⟩

def rot (p q r s : ℝ) : Three :=
  !![((p*r:ℝ):ℂ), ((-q*s:ℝ):ℂ), 0;
     ((q*r:ℝ):ℂ), ((p*s:ℝ):ℂ), 0;
     0, 0, 1]

def push (U M : Three) := Uᴴ * M * U

lemma rotUnit (p q r s : ℝ) (hp : p^2+q^2=1) (hr : r^2=1) (hs : s^2=1) :
    (rot p q r s)ᴴ * rot p q r s = 1 := by
  have a : (p*r)^2+(q*r)^2=1 := by linear_combination r^2*hp + hr
  have b : (-q*s)^2+(p*s)^2=1 := by linear_combination s^2*hp + hs
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [rot,Matrix.mul_apply,Fin.sum_univ_three] <;> norm_cast <;> try ring1
  · nlinarith [a]
  · nlinarith [b]

lemma minorSame (M : Three) (p q r s : ℝ) (hp : p^2+q^2=1) (hr : r^2=1) (hs : s^2=1) :
    let N := push (rot p q r s) M
    N 0 0 * N 1 1 - N 0 1 * N 1 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  let J : Two := !![((p*r:ℝ):ℂ), ((-q*s:ℝ):ℂ); ((q*r:ℝ):ℂ), ((p*s:ℝ):ℂ)]
  let A : Two := !![M 0 0, M 0 1; M 1 0, M 1 1]
  have hJ : Jᴴ * J = 1 := by
    ext a b : 1
    have e (i j : Fin 3) := congrArg (fun C => C i j) (rotUnit p q r s hp hr hs)
    fin_cases a <;> fin_cases b
    · simpa [rot,J,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using e 0 0
    · simpa [rot,J,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using e 0 1
    · simpa [rot,J,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using e 1 0
    · simpa [rot,J,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using e 1 1
  have t : (Jᴴ * A * J).det = A.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hJ,Matrix.det_one,one_mul]
  rw [Matrix.det_fin_two,Matrix.det_fin_two] at t
  simpa [push,rot,J,A,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using t

lemma topPush (p q r s x y : ℝ) (hx : p^2-q^2=x) (hy : 2*p*q=y)
    (hr : r^2=1) (hs : s^2=1) (hxy : x^2+y^2=1)
    (T : Three) (ha : T 0 0 = (x:ℂ)) (hb : T 1 1 = -(x:ℂ))
    (hc : T 0 1 = (y:ℂ)) (hd : T 1 0 = (y:ℂ)) :
    let N := push (rot p q r s) T
    N 0 0 = 1 ∧ N 1 1 = -1 ∧ N 0 1 = 0 ∧
    (N 0 2).re = r * (p * (T 0 2).re + q * (T 1 2).re) ∧
    (N 1 2).re = s * (p * (T 1 2).re - q * (T 0 2).re) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [push,rot,Matrix.mul_apply,Fin.sum_univ_three,ha,hb,hc,hd]
    norm_cast
    linear_combination r^2*x*hx + r^2*y*hy + r^2*hxy + hr
  · simp [push,rot,Matrix.mul_apply,Fin.sum_univ_three,ha,hb,hc,hd]
    norm_cast
    norm_num
    linear_combination -s^2*x*hx - s^2*y*hy - s^2*hxy - hs
  · simp [push,rot,Matrix.mul_apply,Fin.sum_univ_three,ha,hb,hc,hd]
    norm_cast
    linear_combination r*s*y*hx - r*s*x*hy
  · simp [push,rot,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  · simp [push,rot,Matrix.mul_apply,Fin.sum_univ_three]
    ring

lemma pushHerm (U T : Three) (ht : T.IsHermitian) : (push U T).IsHermitian := by
  simp only [Matrix.IsHermitian,push,conjTranspose_mul,conjTranspose_conjTranspose,ht.eq,Matrix.mul_assoc]

def combo (A B : Three) (x y : ℝ) := (x:ℂ) • A + (y:ℂ) • B

lemma comboHerm (A B : Three) (ha : A.IsHermitian) (hb : B.IsHermitian) (x y : ℝ) :
    (combo A B x y).IsHermitian := by
  simp [Matrix.IsHermitian,combo,ha.eq,hb.eq]

lemma spanPush (U A B : Three) (hu : Uᴴ * U = 1)
    (x y : ℝ) (hx : x^2+y^2=1)
    (M : Three) (m : ∃ a b d : ℂ, M = a • (1:Three) + b • A + d • B) :
    ∃ a b d : ℂ, push U M = a • (1 : Three) + b • push U (combo A B x y) +
      d • push U (combo A B (-y) x) := by
  obtain ⟨a,b,d,rfl⟩ := m
  have hc : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast hx
  refine ⟨a,b*x+d*y,d*x-b*y,?_⟩
  simp only [push,combo,Complex.ofReal_neg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,hu]
  have bb : (b*x+d*y)*x+(d*x-b*y)*(-y)=b := by linear_combination b*hc
  have dd : (b*x+d*y)*y+(d*x-b*y)*x=d := by linear_combination d*hc
  simp only [smul_add,smul_smul]
  rw [show ∀ X : Three, b • X = ((b*x+d*y)*x) • X + ((d*x-b*y)*(-y)) • X from
      fun X => by rw [← add_smul,bb],
    show ∀ X : Three, d • X = ((b*x+d*y)*y) • X + ((d*x-b*y)*x) • X from
      fun X => by rw [← add_smul,dd]]
  abel

end
end PencilRead
open PencilRead

theorem qubit_readout_coupling_determinant (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : is_povm 3 E) (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (spanE : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • A + d • B)
    (a0 : A 0 0 = 1) (a1 : A 1 1 = -1) (a2 : A 0 1 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 0 1 = 1)
    {δ : ℝ} (hd : 0 < δ)
    (hdet : (A 0 2).re * (B 1 2).re - (B 0 2).re * (A 1 2).re ≤ -δ)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    Real.sqrt (δ / (1+δ)) * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  obtain ⟨x,y,hxy,hm,hb⟩ := balanced (A 0 2).re (B 0 2).re (A 1 2).re (B 1 2).re
    (by linarith)
  obtain ⟨p,q,hp,hx,hy⟩ := halfAngle x y hxy
  have k : bal (p^2-q^2) (2*p*q) ((A 0 2).re*x+(B 0 2).re*y)
      ((A 1 2).re*x+(B 1 2).re*y) = 0 := by rw [hx,hy]; exact hb
  let l := Real.sqrt (δ / 2)
  have hl : 0 < l := by unfold l; positivity
  have hδ : 2*l^2 = δ := by rw [show l^2 = δ / 2 from Real.sq_sqrt (by positivity)];ring
  obtain ⟨r,s,hr,hs,hu,hv⟩ := signs p q _ _ l hl hp (by linarith) k
  let U := rot p q r s
  have us : Uᴴ * U = 1 := rotUnit p q r s hp hr hs
  have uu := mul_eq_one_comm.mp us
  let F := fun i => push U (E i)
  have hF : is_povm 3 F := by
    refine ⟨fun i => (hE.1 i).conjTranspose_mul_mul_same U,?_⟩
    simp only [F,push,← Matrix.sum_mul,← Matrix.mul_sum,hE.2,Matrix.mul_one,us]
  have eq (b : Bool) : qubit_measurement_coherence F b = qubit_measurement_coherence E b := by
    simpa only [F,push,conjTranspose_conjTranspose] using
      qubit_measurement_coherence_unitary_conj Uᴴ (by rw [conjTranspose_conjTranspose];exact uu) E b
  have he : (∑ i, Real.sqrt (F i 0 0 * F i 1 1 - F i 0 1 * F i 1 0).re) =
      qubit_measurement_coherence F false := by
    rw [eq,← hmax]
    exact sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => Real.sqrt z.re) (minorSame (E i) p q r s hp hr hs)
  let T := combo A B x y
  have ta : T 0 0 = (x:ℂ) := by simp [T,combo,a0,b0]
  have tb : T 1 1 = -(x:ℂ) := by simp [T,combo,a1,b1]
  have tc : T 0 1 = (y:ℂ) := by simp [T,combo,a2,b2]
  have ht : T.IsHermitian := comboHerm A B hA hB x y
  have td : T 1 0 = (y:ℂ) := by rw [← ht.apply 1 0,tc];simp
  obtain ⟨h1,h2,h3,h4,h5⟩ := topPush p q r s x y hx hy hr hs hxy T ta tb tc td
  have te (i : Fin 3) : (T i 2).re = (A i 2).re*x+(B i 2).re*y := by
    simp [T,combo,mul_comm]
  rw [te,te] at h4 h5
  have a := qubit_readout_pencil F hF (push U T) (push U (combo A B (-y) x))
    (pushHerm _ _ ht) (pushHerm _ _ (comboHerm A B hA hB _ _))
    (fun i => spanPush U A B us x y hxy (E i) (spanE i)) h1 h2 h3
    (k:=l) hl (hu.trans_eq h4.symm) (hv.trans_eq h5.symm) he
  rw [eq,eq] at a
  rw [← Real.sqrt_inv,hδ,show ((1:ℝ) + 1/δ)⁻¹ = δ/(1+δ) by
    have dz : 0 < 1 + δ := by positivity
    rw [inv_eq_iff_eq_inv,inv_div]
    field_simp
    <;> ring] at a
  exact a
