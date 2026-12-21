import AFTD.Prelude
import AFTD.Kb.Tcs.QubitQutritTangent
import AFTD.Kb.Tcs.QubitCenterPhase
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.G
import AFTD.Kb.Physics.DiagPhase

/-!
# qubit_center_readout

Topic: quantum   Node: e60af8495ad0

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3 on perfect correction and its dimension threshold, and quant-ph/0403092, Proposition 4 on feedback for a fixed encoding. The sharp lower bound for the stated three-outcome class addresses the case at the threshold.

Let E be a three-outcome POVM on complex three-space, Eᵢ=aᵢ I+xᵢ A+yᵢ B for real aᵢ,xᵢ,yᵢ and Hermitian A,B whose leading blocks are diag(1,−1) and [[0,1],[1,0]], respectively. Suppose hᵢ>0, hᵢ²=(aᵢ+xᵢ)(aᵢ−xᵢ)−yᵢ² and the sum of hᵢ attains the free coherence. Write vᵢ=(xᵢ,yᵢ)ᵀ and W=Σᵢ vᵢvᵢᵀ/hᵢ. If det W > 0 and Σᵢ (aᵢ−r xᵢ)vᵢ/hᵢ=0 for some real r with r²≤1, then the readable coherence of E is at least √(2/3) times its free coherence.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritCenter
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
abbrev Vec := Fin 3 → ℝ

def avg (h f : Vec) := ∑ i, f i / h i

lemma moments (a x y h : Vec) (w t l r : ℝ)
    (hw : (∑ i, x i^2 / h i) = w) (ht : (∑ i, x i*y i / h i) = t)
    (hl : (∑ i, y i^2 / h i) = l)
    (hx : (∑ i, (a i-r*x i)*x i / h i) = 0)
    (hy : (∑ i, (a i-r*x i)*y i / h i) = 0)
    (A B C D F : ℝ) (f : Vec)
    (eq : ∀ i, f i = A*x i^2+B*(x i*y i)+C*y i^2+
        (a i-r*x i)*(D*x i+F*y i)) :
    avg h f = A*w+B*t+C*l := by
  calc
    _ = A*(∑ i, x i^2 / h i)+B*(∑ i, x i*y i / h i)+C*(∑ i, y i^2 / h i)+
        D*(∑ i, (a i-r*x i)*x i / h i)+F*(∑ i, (a i-r*x i)*y i / h i) := by
      unfold avg
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [eq];ring
    _ = _ := by rw [hw,ht,hl,hx,hy];ring

lemma station (a x y h : Vec) (w t l r : ℝ)
    (hw : (∑ i, x i^2 / h i) = w) (ht : (∑ i, x i*y i / h i) = t)
    (hl : (∑ i, y i^2 / h i) = l)
    (hx : (∑ i, (a i-r*x i)*x i / h i) = 0)
    (hy : (∑ i, (a i-r*x i)*y i / h i) = 0)
    (p q u v : ℝ)
    (ha : avg h (fun i => (a i-x i)*(x i*p+y i*q)-y i*(x i*u+y i*v)) = 0)
    (hb : avg h (fun i => (a i+x i)*(x i*u+y i*v)-y i*(x i*p+y i*q)) = 0) :
    (1-r)*(p*w+q*t)+(u*t+v*l)=0 ∧ (1+r)*(u*w+v*t)=p*t+q*l := by
  have m := moments a x y h w t l r hw ht hl hx hy
  constructor
  · rw [m ((r-1)*p) ((r-1)*q-u) (-v) p q (fun i => (a i-x i)*(x i*p+y i*q)-y i*(x i*u+y i*v)) (by intro i;ring)] at ha
    linarith only [ha]
  · rw [m ((1+r)*u) ((1+r)*v-p) (-q) u v (fun i => (a i+x i)*(x i*u+y i*v)-y i*(x i*p+y i*q)) (by intro i;ring)] at hb
    linarith only [hb]

lemma phaseFactors (r z : ℝ) (hz : z^2=1-r^2) :
    ∃ c s : ℝ, 2*c^2=1-r ∧ 2*s^2=1+r ∧ -2*c*s=z := by
  have hr : r ≤ 1 := by nlinarith [sq_nonneg z]
  have hr' : -1 ≤ r := by nlinarith [sq_nonneg z]
  let c := Real.sqrt ((1-r)/2)
  let s := Real.sqrt ((1+r)/2)
  have hc : 2*c^2=1-r := by unfold c; rw [Real.sq_sqrt (by linarith)];ring
  have hs : 2*s^2=1+r := by unfold s; rw [Real.sq_sqrt (by linarith)];ring
  have e : (-2*c*s)^2=z^2 := by
    rw [show (-2*c*s)^2=(2*c^2)*(2*s^2) by ring,hc,hs,hz]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
  · exact ⟨c,s,hc,hs,e⟩
  · exact ⟨c,-s,hc,by simpa using hs,by linarith⟩

def tiltLoss (a x y d h : ℝ) (k j : ℂ) (c s : ℝ) :=
  QutritTilt.loss (a+x) (a-x) y d h k j c ((s:ℂ)*Complex.I)

lemma tiltEq (a x y d h : ℝ) (k j : ℂ) (c s r z : ℝ)
    (hc : 2*c^2=1-r) (hs : 2*s^2=1+r) (hz : -2*c*s=z) :
    2*tiltLoss a x y d h k j c s =
    2*((a-r*x)*d-h^2) + 2*z*(k.re*j.im-k.im*j.re)
      -(1-r)*(k.re^2+k.im^2)-(1+r)*(j.re^2+j.im^2) := by
  simp [tiltLoss,QutritTilt.loss,QutritTilt.out]
  linear_combination ((a+x)*d-(k.re^2+k.im^2))*hc +
    ((a-x)*d-(j.re^2+j.im^2))*hs + 2*(k.re*j.im-k.im*j.re)*hz

def lin (x y : Vec) (p q : ℂ) := fun i => (x i:ℂ)*p+(y i:ℂ)*q

lemma evaluate (a x y h : Vec) (w t l r : ℝ)
    (hw : (∑ i, x i^2 / h i) = w) (ht : (∑ i, x i*y i / h i) = t)
    (hl : (∑ i, y i^2 / h i) = l)
    (hx : (∑ i, (a i-r*x i)*x i / h i) = 0)
    (hy : (∑ i, (a i-r*x i)*y i / h i) = 0)
    (hh : ∀ i, h i^2=(a i+x i)*(a i-x i)-y i^2)
    (e b : ℝ) (p q u v : ℂ) (c s z : ℝ)
    (hc : 2*c^2=1-r) (hs : 2*s^2=1+r) (hz : -2*c*s=z)
    (hf : avg h (fun i => tiltLoss (a i) (x i) (y i) (a i+x i*e+y i*b) (h i)
      (lin x y p q i) (lin x y u v i) c s) ≤ 0) :
    2*((1-r^2)*w+l) +
      2*z*(w*(p.re*u.im-p.im*u.re)+t*(p.re*v.im+q.re*u.im-p.im*v.re-q.im*u.re)+
        l*(q.re*v.im-q.im*v.re)) ≤
      (1-r)*(w*(p.re^2+p.im^2)+2*t*(p.re*q.re+p.im*q.im)+l*(q.re^2+q.im^2))+
      (1+r)*(w*(u.re^2+u.im^2)+2*t*(u.re*v.re+u.im*v.im)+l*(v.re^2+v.im^2)) := by
  let f := fun i => tiltLoss (a i) (x i) (y i) (a i+x i*e+y i*b) (h i)
    (lin x y p q i) (lin x y u v i) c s
  have g : avg h (fun i => 2*f i) ≤ 0 := by
    unfold avg
    simp only [mul_div_assoc,← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hf
  have m := moments a x y h w t l r hw ht hl hx hy
  rw [m (2*(1-r^2)+2*z*(p.re*u.im-p.im*u.re)-
          (1-r)*(p.re^2+p.im^2)-(1+r)*(u.re^2+u.im^2))
        (2*z*(p.re*v.im+q.re*u.im-p.im*v.re-q.im*u.re)-
          2*(1-r)*(p.re*q.re+p.im*q.im)-2*(1+r)*(u.re*v.re+u.im*v.im))
        (2+2*z*(q.re*v.im-q.im*v.re)-
          (1-r)*(q.re^2+q.im^2)-(1+r)*(v.re^2+v.im^2))
        (2*(e-r)) (2*b) (fun i => 2*f i) (by
          intro i
          unfold f
          rw [tiltEq _ _ _ _ _ _ _ _ _ _ _ hc hs hz,hh]
          simp [lin]
          ring)] at g
  linarith only [g]

lemma force (E : Fin 3 → Three) (a x y h : Vec) (w t l r : ℝ)
    (hp : ∀ i, 0 < h i) (hr : r^2 ≤ 1) (hd : t^2 < w*l)
    (hw : (∑ i, x i^2 / h i) = w) (ht : (∑ i, x i*y i / h i) = t)
    (hl : (∑ i, y i^2 / h i) = l)
    (hx : (∑ i, (a i-r*x i)*x i / h i) = 0)
    (hy : (∑ i, (a i-r*x i)*y i / h i) = 0)
    (hh : ∀ i, h i^2=(a i+x i)*(a i-x i)-y i^2)
    (e b : ℝ) (p q u v : ℂ)
    (he : ∀ i, E i = QutritTilt.mat (a i+x i) (a i-x i) (y i)
      (a i+x i*e+y i*b) (lin x y p q i) (lin x y u v i))
    (hm : (∑ i, h i) = qubit_measurement_coherence E false) :
    ∃ s z : ℝ, s^2+z^2=1 ∧
      2 ≤ (s*q.re+z*q.im)*(s*u.re+z*u.im)-(s*p.re+z*p.im)*(s*v.re+z*v.im) := by
  have test := qubit_qutrit_tangent E (fun i => a i+x i) (fun i => a i-x i) y
    (fun i => a i+x i*e+y i*b) h (lin x y p q) (lin x y u v) he hp hh hm
  have h1 := (test 0 (-1) (by norm_num)).1
  have h2 := (test 1 0 (by norm_num)).1
  have ha := congrArg Complex.re h1
  have hb := congrArg Complex.re h2
  have hA := congrArg Complex.im h1
  have hB := congrArg Complex.im h2
  simp [Complex.re_sum,Complex.im_sum,lin] at ha hb hA hB
  have st := station a x y h w t l r hw ht hl hx hy
  obtain ⟨f,g⟩ := st p.re q.re u.re v.re ha hb
  obtain ⟨F,G⟩ := st p.im q.im u.im v.im hA hB
  have hw' : 0 ≤ w := by
    rw [← hw]
    exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).le
  have hl' : 0 < l := pos_of_mul_pos_right ((sq_nonneg t).trans_lt hd) hw'
  have hL : 0 < (1-r^2)*w+l := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hr) hw') hl'
  apply qubit_center_phase w t l r (Real.sqrt (1-r^2)) _ _ _ _ _ _ _ _ (sub_pos.mpr hd)
    hL (Real.sq_sqrt (sub_nonneg.mpr hr)) f g F G
  intro z hz
  obtain ⟨c,s,hc,hs,heq⟩ := phaseFactors r z hz
  have hcs : conj (c:ℂ)*c+conj ((s:ℂ)*Complex.I)*((s:ℂ)*Complex.I)=1 := by
    apply Complex.ext <;> simp <;> linarith only [hc,hs]
  exact evaluate a x y h w t l r hw ht hl hx hy hh e b p q u v c s z hc hs heq
    (test c _ hcs).2

end
end QutritCenter

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritCenter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def phase (s z : ℝ) : Fin 3 → ℂ := ![1,1,(⟨s,-z⟩:ℂ)]
def diagPhase (s z : ℝ) : Three := Matrix.diagonal (phase s z)

lemma pushVal (s z : ℝ) (M : Three) (i j : Fin 3) :
    push (diagPhase s z) M i j=conj (phase s z i)*M i j*phase s z j := by
  simp [push,diagPhase,Matrix.diagonal_mul,Matrix.mul_diagonal]

lemma phaseIso (s z : ℝ) (h : s^2+z^2=1) :
    (diagPhase s z)ᴴ * diagPhase s z=1 := by
  have hu : conj (⟨s,-z⟩:ℂ)*(⟨s,-z⟩:ℂ)=1 := by
    apply Complex.ext <;> simp <;> nlinarith
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [diagPhase,Matrix.mul_diagonal,phase,hu]

lemma phaseRead (E : Fin 3 → Three) (hE : is_povm 3 E) (A B : Three)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (spanE : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Three) + b • A + d • B)
    (a0 : A 0 0 = 1) (a1 : A 1 1 = -1) (a2 : A 0 1 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 0 1 = 1)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (s z : ℝ) (hs : s^2+z^2=1)
    (hd : 2 ≤ (s*(B 0 2).re+z*(B 0 2).im)*(s*(A 1 2).re+z*(A 1 2).im)-
      (s*(A 0 2).re+z*(A 0 2).im)*(s*(B 1 2).re+z*(B 1 2).im)) :
    Real.sqrt (2/3) * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  let U := diagPhase s z
  have us : Uᴴ * U = 1 := phaseIso s z hs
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
    simp [F,U,pushVal,phase]
  have hspan (i : Fin 3) :
      ∃ a b d : ℂ, F i = a • (1:Three) + b • push U A + d • push U B := by
    obtain ⟨a,b,d,hi⟩ := spanE i
    refine ⟨a,b,d,?_⟩
    simp only [F,hi,push,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,us]
  have det : (push U A 0 2).re * (push U B 1 2).re -
      (push U B 0 2).re * (push U A 1 2).re ≤ -2 := by
    simp [U,pushVal,phase]
    linarith only [hd]
  have h := qubit_readout_coupling_determinant F hF (push U A) (push U B)
    (pushHerm _ _ hA) (pushHerm _ _ hB) hspan
    (by simp [U,pushVal,phase,a0]) (by simp [U,pushVal,phase,a1]) (by simp [U,pushVal,phase,a2])
    (by simp [U,pushVal,phase,b0]) (by simp [U,pushVal,phase,b1]) (by simp [U,pushVal,phase,b2])
    (δ:=2) (by norm_num) det he
  rw [eq,eq,show (1:ℝ)+2=3 by norm_num] at h
  exact h

lemma diagRe (A : Three) (hA : A.IsHermitian) :
    ((A 2 2).re:ℂ)=A 2 2 := by
  have h := congrArg Complex.im (hA.apply 2 2)
  simp at h
  apply Complex.ext <;> simp;linarith

lemma blocks (E : Fin 3 → Three) (A B : Three)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a0 : A 0 0 = 1) (a1 : A 1 1 = -1) (a2 : A 0 1 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 0 1 = 1)
    (a x y : Vec)
    (spanE : ∀ i, E i = (a i:ℂ) • (1 : Three) + (x i:ℂ) • A + (y i:ℂ) • B) (i : Fin 3) :
    E i = QutritTilt.mat (a i+x i) (a i-x i) (y i)
      (a i+x i*(A 2 2).re+y i*(B 2 2).re)
      (lin x y (A 0 2) (B 0 2) i) (lin x y (A 1 2) (B 1 2) i) := by
  have a3 : A 1 0=0 := by rw [← hA.apply 1 0,a2];simp
  have b3 : B 1 0=1 := by rw [← hB.apply 1 0,b2];simp
  rw [spanE]
  ext j k : 1
  fin_cases j <;> fin_cases k <;>
    simp [QutritTilt.mat,lin,a0,a1,a2,a3,b0,b1,b2,b3,diagRe A hA,diagRe B hB,
      show conj (A 0 2)=A 2 0 from hA.apply _ _, show conj (A 1 2)=A 2 1 from hA.apply _ _,
      show conj (B 0 2)=B 2 0 from hB.apply _ _, show conj (B 1 2)=B 2 1 from hB.apply _ _] <;> ring

end
end QutritCenter
open QutritCenter

theorem qubit_center_readout (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : is_povm 3 E) (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a0 : A 0 0 = 1) (a1 : A 1 1 = -1) (a2 : A 0 1 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 0 1 = 1)
    (a x y h : Fin 3 → ℝ)
    (spanE : ∀ i, E i = (a i:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (x i:ℂ) • A + (y i:ℂ) • B)
    (hp : ∀ i, 0 < h i) (hh : ∀ i, h i^2=(a i+x i)*(a i-x i)-y i^2)
    (hm : (∑ i, h i) = qubit_measurement_coherence E false)
    (r : ℝ) (hr : r^2 ≤ 1)
    (hd : (∑ i, x i*y i / h i)^2 < (∑ i, x i^2 / h i)*(∑ i, y i^2 / h i))
    (hx : (∑ i, (a i-r*x i)*x i / h i) = 0)
    (hy : (∑ i, (a i-r*x i)*y i / h i) = 0) :
    Real.sqrt (2/3) * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  have he := blocks E A B hA hB a0 a1 a2 b0 b1 b2 a x y spanE
  obtain ⟨s,z,hs,hz⟩ := force E a x y h _ _ _ r hp hr hd rfl rfl rfl hx hy hh
    _ _ _ _ _ _ he hm
  have hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false := by
    rw [← hm]
    apply sum_congr rfl
    intro i _
    rw [he]
    simp [QutritTilt.mat]
    rw [← pow_two]
    rw [← hh,Real.sqrt_sq (hp i).le]
  exact phaseRead E hE A B hA hB (fun i => ⟨a i,x i,y i,spanE i⟩)
    a0 a1 a2 b0 b1 b2 hmax s z hs hz
