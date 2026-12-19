import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicEvenNorm
import AFTD.Kb.NumberTheory.SternDiatomicFilteredEvenDiscriminant
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_filtered_odd_pencil

Topic: elementary_number_theory   Node: a593c27fee67

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Companion to the even-order descent toward stern_diatomic_filtered_dyadic_nonvanishing.

Let h,m be natural numbers and z a complex root of z²+z+1. Write s for the diatomic sequence over the complex numbers and t(j)=s(j)+s(j+1)+s(j+2). Write P(f,r,w) for the order-r determinant with zero-based entries f(h+i+j+1)−w f(h+i+j). If T is the determinant of order 2m+1 with entries t(2h+i+j), then (z−z²)T equals (−1)^m times twice the difference z P(s,m+1,z) P(t,m,z²) − z² P(s,m+1,z²) P(t,m,z).
-/

set_option maxHeartbeats 4400000
set_option maxRecDepth 3500

namespace DiatomicPencil
noncomputable section
open Matrix LUMoment DiatomicDisc Filter Topology
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin (n+1) → ℂ
abbrev Rect (n : ℕ) := Mat n (n+1)
def stack (x : Row n) (K : Rect n) : Mat (n+1) (n+1) := Matrix.of (Fin.cons x K)
lemma fstStack (x : Row n) (K : Rect n) : stack x K 0 = x := by rfl
lemma sndStack (x : Row n) (K : Rect n) (i : Fin n) : stack x K i.succ = K i := by
  exact Fin.cons_succ (α:=fun _=>Row n) x K i
def phi (K : Rect n) : Row n →ₗ[ℂ] ℂ :=
  (LinearMap.proj (0:Fin (n+1))).comp (stack 0 K)ᵀ.cramer
lemma phiEq (K : Rect n) (x : Row n) : phi K x = (stack x K).det := by
  change (stack 0 K)ᵀ.cramer x 0=_
  rw [cramer_transpose_apply]
  congr 1
  ext i j
  cases i using Fin.cases <;> simp [fstStack,sndStack]
lemma vanish (K : Rect n) (i : Fin n) : phi K (K i)=0 := by
  rw [phiEq]
  exact det_zero_of_row_eq (show (0:Fin (n+1))≠i.succ by exact (Fin.succ_ne_zero _).symm)
    (by rw [fstStack,sndStack])
def delta (i : Fin (n+1)) : Row n := fun j=>if i=j then 1 else 0
def wt (K : Rect n) : Row n := fun j=>phi K (delta j)
lemma pairWt (K : Rect n) (x : Row n) : ∑ j,wt K j*x j=phi K x := by
  have e : ∑ j,x j • delta j=x := by
    funext i
    simp [delta,Finset.sum_apply]
  have f:=congrArg (phi K) e
  simp only [map_sum,map_smul,smul_eq_mul] at f
  exact (Finset.sum_congr rfl fun j _=>mul_comm _ _).trans f
def leg (n : ℕ) : Rect n := Matrix.of fun i=>delta i.succ
lemma leg_mul {m : ℕ} (A : Mat (n+1) m) (i : Fin n) (j : Fin m) :
    (leg n*A) i j=A i.succ j := by simp [leg,delta,Matrix.mul_apply]
lemma leg_top (n : ℕ) : leg n * (leg n)ᵀ=1 := by
  ext i j
  rw [leg_mul]
  simp [leg,delta,Matrix.one_apply,eq_comm]
lemma stacked_det (K : Rect n) :
    (stack (delta 0) K).det=(leg n*Kᵀ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [fstStack,delta,Fin.succAbove_zero,show ∀ i:Fin n,(0:Fin (n+1))≠i.succ from fun i=>(Fin.succ_ne_zero i).symm]
  rw [←det_transpose (leg n*Kᵀ)]
  apply congrArg Matrix.det
  ext i j
  simp [sndStack,leg_mul]



def fan (n : ℕ) : Mat (n+1) (n+1) := 1-(leg n)ᵀ*leg n
lemma fanTop (n : ℕ) (j : Fin (n+1)) : fan n 0 j=delta 0 j := by
  have z (i : Fin n) : i.succ ≠ 0 := Fin.succ_ne_zero i
  simp [fan,Matrix.mul_apply,Matrix.one_apply,leg,delta,z]
lemma fanLow (n : ℕ) (i : Fin n) (j : Fin (n+1)) : fan n i.succ j=0 := by
  cases j using Fin.cases <;> simp [fan,Matrix.mul_apply,Matrix.one_apply,leg,delta,eq_comm]
def exchange (n : ℕ) := fromBlocks (fan n) (leg n)ᵀ (leg n) 0
lemma detExchange (n : ℕ) : (exchange n).det=(-1:ℂ)^n := by
  let P:=fromRows (leg n)ᵀ (-(1 : Mat n n))
  let Q:=fromCols (leg n) (-(1 : Mat n n))
  have h : exchange n=1-P*Q := by
    rw [exchange,show (1:Matrix (Fin (n+1) ⊕ Fin n) _ ℂ) =
      fromBlocks (1:Mat (n+1) (n+1)) 0 0 (1:Mat n n) from fromBlocks_one.symm]
    simp only [P,Q,fromRows_mul_fromCols,Matrix.mul_neg,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_one]
    ext i j
    cases i <;> cases j <;> simp [fan,Matrix.one_apply]
  rw [h,det_one_sub_mul_comm]
  simp [Q,P,fromCols_mul_fromRows,leg_top,Matrix.det_neg]

lemma stackW (x : Row n) : (stack x (leg n)).det=x 0 := by
  rw [det_succ_column_zero,Fin.sum_univ_succ]
  have z (i : Fin n) : i.succ ≠ 0 := Fin.succ_ne_zero i
  have e : (stack x (leg n)).submatrix Fin.succ Fin.succ=1 := by
    ext i j
    simp [sndStack,leg,delta,Matrix.one_apply]
  simp only [Fin.succAbove_zero,e,det_one]
  simp [fstStack,sndStack,leg,delta,z]



def board (A : Mat (n+1) (n+1)) (K : Rect n) := fromBlocks A Kᵀ K 0
def reduceR (A : Mat (n+1) (n+1)) (K : Rect n) : Row n := fun j=>phi K (Aᵀ j)
lemma exchMul (X : Mat (n+1) (n+1)) (Y : Rect n) :
    fan n * X + (leg n)ᵀ * Y=stack (X 0) Y := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [fstStack,Matrix.mul_apply,fanTop,leg,delta]
  | succ i => simp [sndStack,Matrix.mul_apply,fanLow,leg,delta]

lemma genRegular (A : Mat (n+1) (n+1)) (K : Rect n) (hK : wt K 0 ≠ 0) :
    (board A K).det=(-1:ℂ)^n*phi K (reduceR A K) := by
  let W := stack (wt K) (leg n)
  let E := fromBlocks W (0 : Mat (n+1) n) 0 (1 : Mat n n)
  have wA : (W*A) 0=reduceR A K := by
    funext j
    rw [Matrix.mul_apply,show W 0=wt K from fstStack _ _]
    exact pairWt K (Aᵀ j)
  have wK : fan n*(W*Kᵀ)=0 := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      simp only [Matrix.mul_apply,fanTop,delta,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
        Finset.mem_univ,if_true,transpose_apply,show W 0=wt K from fstStack _ _,Matrix.zero_apply]
      exact (pairWt K (K j)).trans (vanish K j)
    | succ i => simp [Matrix.mul_apply,fanLow]
  have lw : leg n * W=leg n := by
    ext i j
    rw [leg_mul]
    exact congrFun (sndStack (wt K) (leg n) i) j
  have e : exchange n * (E * board A K) =
      fromBlocks (stack (reduceR A K) K) 0 (leg n*A) (leg n*Kᵀ) := by
    simp only [exchange,E,board,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
      zero_add,add_zero,exchMul,wA,wK]
    rw [← Matrix.mul_assoc,lw,← Matrix.mul_assoc (leg n) W,lw]
  have q:=congrArg Matrix.det e
  unfold E at q
  rw [det_mul,detExchange,det_mul,det_fromBlocks_zero₂₁,det_one,mul_one,
      show W.det=wt K 0 from stackW _,det_fromBlocks_zero₁₂,←stacked_det,←phiEq,←phiEq] at q
  apply mul_right_cancel₀ hK
  have s : ((-1:ℂ)^n)^2=1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  change (-1:ℂ)^n * (wt K 0 * (board A K).det) = phi K (reduceR A K) * wt K 0 at q
  linear_combination (-1:ℂ)^n*q - (wt K 0 * (board A K).det)*s



lemma allRanks (A : Mat (n+1) (n+1)) (K : Rect n) :
    (board A K).det=(-1:ℂ)^n*phi K (reduceR A K) := by
  let R := fun z : ℂ=>z • (leg n) + K
  have cr : Continuous R := by unfold R;fun_prop
  have cphi (v : ℂ → Row n) (hv : Continuous v) : Continuous (fun z=>phi (R z) (v z)) := by
    simp only [phiEq]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases i using Fin.cases with
    | zero => simp only [fstStack]; exact (continuous_apply j).comp hv
    | succ i => simp only [sndStack]; exact (continuous_apply j).comp ((continuous_apply i).comp cr)
  let F := fun z => (board A (R z)).det
  let G := fun z => (-1:ℂ)^n*phi (R z) (reduceR A (R z))
  have f : Continuous F := by
    apply Continuous.matrix_det
    exact Continuous.matrix_fromBlocks continuous_const cr.matrix_transpose cr continuous_const
  have g : Continuous G := by
    exact continuous_const.mul (cphi _ (continuous_pi fun i => cphi (fun _=>Aᵀ i) continuous_const))
  have he : F =ᶠ[𝓝[≠] (0:ℂ)] G := by
    have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ spectrum ℂ (-(leg n*Kᵀ)) :=
      (Matrix.finite_spectrum _).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite _)
    filter_upwards [hn] with z hz
    have e : IsUnit (leg n*(R z)ᵀ) := by
      simpa [R,Algebra.algebraMap_eq_smul_one,Matrix.mul_add,Matrix.mul_smul,leg_top]
        using spectrum.notMem_iff.mp hz
    apply genRegular
    unfold wt
    rw [phiEq,stacked_det]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp e).ne_zero
  have hz : F 0=G 0 :=
    tendsto_nhds_unique_of_eventuallyEq (f.continuousWithinAt) (g.continuousWithinAt) he
  simpa [F,G,R] using hz



def capRect (h n : ℕ) : Rect n := Matrix.of (fun i j=>tD (i.val+j.val+h))
def coeff (h n i : ℕ) := phi (capRect h n) (fun j=>sD (j.val+i+h))
def pol (n : ℕ) (z : ℂ) : Row n := fun j=>z^j.val
def pen (h : ℕ) (f : ℕ→ℂ) (m : ℕ) (w : ℂ) :=
  (hankel (fun j=>f (j+1)-w*f j) h m).det

lemma recurrence (h n i : ℕ) (hi : i<n) :
    coeff h n i + coeff h n (i+1) + coeff h n (i+2)=0 := by
  unfold coeff
  rw [←map_add,←map_add]
  refine Eq.trans ?_ (vanish (capRect h n) ⟨i,hi⟩)
  congr 1
  funext j
  simp only [Pi.add_apply,capRect,Matrix.of_apply,tD]
  rw [show j.val+i+h=i+j.val+h by omega,show j.val+(i+1)+h=i+j.val+h+1 by omega,
    show j.val+(i+2)+h=i+j.val+h+2 by omega]

def shiftOp (z : ℂ) (n : ℕ) : Mat (n+1) (n+1) := changeMat (pairC (-z)) (n+1)
lemma shiftDet (z : ℂ) (n : ℕ) : (shiftOp z n).det=1 := detChange _ rfl _
lemma shiftZero (z : ℂ) (n : ℕ) {k : ℕ} (X : Mat (n+1) k) :
    (shiftOp z n*X) 0=X 0 := by
  funext j
  have e (i : Fin (n+1)) : 0=i.val ↔ 0=i := by rw [Fin.ext_iff,Fin.val_zero]
  simp [shiftOp,Matrix.mul_apply,changeMat,liftV,e]
lemma shiftSucc (z : ℂ) (n : ℕ) {k : ℕ} (X : Mat (n+1) k) (i : Fin n) (j : Fin k) :
    (shiftOp z n*X) i.succ j=X i.succ j-z*X i.castSucc j := by
  have e : shiftOp z n i.succ=delta i.succ-z • delta i.castSucc := by
    funext b
    change liftV (pairC (-z)) (fun x=>if x=b.val then 1 else 0) (i.val+1)=_
    rw [pairApply]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,delta,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    ring
  rw [Matrix.mul_apply,e]
  simp [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,delta,mul_assoc,←Finset.mul_sum]

lemma evalD (h n : ℕ) (z w : ℂ) (hs : z+w= -1) (hp : z*w=1) :
    coeff h n 1-z*coeff h n 0=pen h sD (n+1) z := by
  let M:=hankel (fun j => sD (j+1)-z*sD j) h (n+1)
  let r : Row n:=fun j=>sD (j.val+1+h)-z*sD (j.val+0+h)
  have e : shiftOp w n*M=stack r (capRect h n) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [shiftZero,fstStack]
      simp [M,r,hankel,show j.val+1+h=j.val+h+1 by omega]
    | succ i =>
      rw [shiftSucc,sndStack]
      simp only [M,hankel,Fin.val_succ,Fin.val_castSucc,capRect,Matrix.of_apply,tD,
        show i.val+1+j.val+h=i.val+j.val+h+1 by omega]
      linear_combination sD (i.val+j.val+h)*hp - sD (i.val+j.val+h+1)*hs
  have u : phi (capRect h n) r=pen h sD (n+1) z := by
    rw [phiEq,←e,det_mul,shiftDet,one_mul];rfl
  unfold coeff
  rw [←smul_eq_mul,←map_smul,←map_sub]
  exact u

lemma evalE (h n : ℕ) (z : ℂ) :
    phi (capRect h n) (pol n z) = pen h tD n z := by
  let K := capRect h n
  let X := stack (pol n z) K
  have e : (shiftOp z n * Xᵀ)ᵀ = stack (delta 0) (K * (shiftOp z n)ᵀ) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      rw [fstStack,transpose_apply]
      cases j using Fin.cases with
      | zero => rw [shiftZero,transpose_apply];simp [X,fstStack,pol,delta]
      | succ j =>
        rw [shiftSucc,transpose_apply,transpose_apply]
        simp [X,fstStack,pol,pow_succ,delta,(Fin.succ_ne_zero j).symm,mul_comm]
    | succ i =>
      rw [sndStack,transpose_mul,transpose_transpose,Matrix.mul_apply,Matrix.mul_apply,
        show X i.succ=K i from sndStack _ _ _]
  have y : leg n * (K*(shiftOp z n)ᵀ)ᵀ = hankel (fun j=>tD (j+1)-z*tD j) h n := by
    ext i j
    rw [leg_mul,transpose_mul,transpose_transpose,shiftSucc]
    simp [K,capRect,hankel,show j.val+(i.val+1)+h=i.val+j.val+h+1 by omega, Nat.add_comm j.val i.val]
  have f := congrArg Matrix.det e
  rw [det_transpose,det_mul,det_transpose,shiftDet,one_mul,stacked_det,y] at f
  rw [phiEq]
  exact f



lemma coeffD (h n : ℕ) (z w : ℂ) (hs : z+w= -1) (hp : z*w=1) (j : ℕ) (hj : j≤n) :
    coeff h n (j+1) - z * coeff h n j = w^j * pen h sD (n+1) z := by
  induction j with
  | zero => rw [pow_zero,one_mul,evalD h n z w hs hp]
  | succ j ih =>
    rw [pow_succ',mul_assoc,←ih (by omega)]
    linear_combination recurrence h n j (by omega) +
      coeff h n j * hp - coeff h n (j+1)*hs

def headM (h n : ℕ) : Mat (n+1) (n+1) := Matrix.of fun i j=>2*(sD (i.val+j.val+h)+sD (i.val+j.val+h+1))
lemma evalReduce (h n : ℕ) (j : Fin (n+1)) :
    reduceR (headM h n) (capRect h n) j=2*(coeff h n j.val+coeff h n (j.val+1)) := by
  unfold reduceR coeff
  rw [←map_add,←smul_eq_mul,←map_smul]
  congr 1
  funext i
  simp [headM,show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega]

lemma sumBoard (h n : ℕ) (z w : ℂ) (hs : z+w= -1) (hp : z*w=1) :
    (z-w)*(board (headM h n) (capRect h n)).det =
      (-1:ℂ)^n*2*(z*pen h sD (n+1) z*pen h tD n w-w*pen h sD (n+1) w*pen h tD n z) := by
  have e : (z-w) • reduceR (headM h n) (capRect h n) =
      (2:ℂ) • ((z*pen h sD (n+1) z) • pol n w - (w*pen h sD (n+1) w) • pol n z) := by
    funext j
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,evalReduce,pol]
    have u:=coeffD h n z w hs hp j.val (by omega)
    have v:=coeffD h n w z ((add_comm w z).trans hs) ((mul_comm w z).trans hp) j.val (by omega)
    linear_combination 2*z*u-2*w*v+2*(z-w)*coeff h n j.val*hs
  have q := congrArg (phi (capRect h n)) e
  simp only [map_smul,map_sub,evalE,smul_eq_mul] at q
  rw [allRanks]
  linear_combination (-1:ℂ)^n * q



def link (n : ℕ) : Mat (n+1) n := Matrix.of fun i j =>
  (if i=j.castSucc then 1 else 0) + (if i=j.succ then 1 else 0)
lemma linkR {k : ℕ} (A : Mat k (n+1)) (i : Fin k) (j : Fin n) :
    (A * link n) i j = A i j.castSucc + A i j.succ := by
  simp [link,Matrix.mul_apply,mul_add,Finset.sum_add_distrib]
lemma linkL {k : ℕ} (A : Mat (n+1) k) (i : Fin n) (j : Fin k) :
    ((link n)ᵀ * A) i j = A i.castSucc j + A i.succ j := by
  simp [link,Matrix.mul_apply,add_mul,Finset.sum_add_distrib]
def sideM (h n : ℕ) : Mat (n+1) n :=
  Matrix.of fun i j=>tD (2*(i.val+j.val+h)+1)

lemma headLink (h n : ℕ) :
    headM h n * link n-(capRect h n)ᵀ=sideM h n := by
  ext i j
  rw [Matrix.sub_apply,linkR]
  simp only [headM,capRect,sideM,Matrix.of_apply,Fin.val_castSucc,Fin.val_succ,
    transpose_apply,odT, Nat.add_comm j.val i.val,show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega]
  simp only [tD]
  ring
lemma tailLink (h n : ℕ) :
    (link n)ᵀ*sideM h n-capRect h n*link n=hankel (fun k=>tD (2*(k+1))) h n := by
  ext i j
  rw [Matrix.sub_apply,linkR,linkL]
  simp only [capRect,sideM,Matrix.of_apply,Fin.val_castSucc,Fin.val_succ,hankel,odT,evT,
    show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega,
    show i.val+1+j.val+h=i.val+j.val+h+1 by omega]
  simp only [tD]
  ring

def alter (n : ℕ) := fromBlocks (1:Mat (n+1) (n+1)) (link n) 0 (-(1 : Mat n n))
lemma alterSq (n : ℕ) : (alter n).det^2=1 := by
  rw [alter,det_fromBlocks_zero₂₁,det_one,one_mul,Matrix.det_neg,det_one,mul_one,Fintype.card_fin,←pow_mul,mul_comm n 2,pow_mul]
  norm_num

lemma multiplyLink (h n : ℕ) :
    (alter n)ᵀ * (board (headM h n) (capRect h n) * alter n) =
    fromBlocks (headM h n) (sideM h n) (sideM h n)ᵀ (hankel (fun k=>tD (2*(k+1))) h n) := by
  have a : (headM h n)ᵀ=headM h n := by
    ext i j
    simp only [headM,transpose_apply,Matrix.of_apply,Nat.add_comm i.val j.val]
  have e := congrArg Matrix.transpose (headLink h n)
  rw [transpose_sub,transpose_mul,transpose_transpose,a] at e
  simp only [alter,board,fromBlocks_transpose,fromBlocks_multiply,transpose_neg,transpose_one,
    transpose_zero,Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,
    Matrix.neg_mul,zero_add,add_zero,←sub_eq_add_neg,sub_zero,headLink,tailLink,e]



lemma parity (h n : ℕ) :
    (hankel tD (2*h) (2*n+1)).det=(board (headM h n) (capRect h n)).det := by
  let g:=DiatomicBlocks.split (n+1) n (2*n+1) (by omega) (by omega) (by omega)
  have q : (hankel tD (2*h) (2*n+1)).submatrix g g =
      (alter n)ᵀ * (board (headM h n) (capRect h n) * alter n) := by
    rw [multiplyLink]
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change tD (2*i.val+2*j.val+2*h)=2*(sD (i.val+j.val+h)+sD (i.val+j.val+h+1))
        rw [show 2*i.val+2*j.val+2*h=2*(i.val+j.val+h) by omega,evT]
      | inr j =>
        change tD (2*i.val+(2*j.val+1)+2*h)=tD (2*(i.val+j.val+h)+1)
        congr 1
        omega
    | inr i =>
      cases j with
      | inl j =>
        change tD (2*i.val+1+2*j.val+2*h)=tD (2*(j.val+i.val+h)+1)
        congr 1
        omega
      | inr j =>
        change tD (2*i.val+1+(2*j.val+1)+2*h)=tD (2*((i.val+j.val+h)+1))
        congr 1
        omega
  rw [←det_submatrix_equiv_self g,q,det_mul,det_transpose,det_mul,
    ←mul_assoc,mul_comm (alter n).det,mul_assoc,←sq,alterSq,mul_one]
end
end DiatomicPencil

theorem stern_diatomic_filtered_odd_pencil (h m : ℕ) (z : ℂ) (hz : z^2+z+1=0) :
    let s := fun j => (sternDiatomic j : ℂ)
    let t := fun j => s j + s (j+1) + s (j+2)
    let P := fun (f : ℕ → ℂ) (r : ℕ) (w : ℂ) =>
      (LUMoment.hankel (fun j => f (j+1)-w*f j) h r).det
    (z-z^2)*(LUMoment.hankel t (2*h) (2*m+1)).det =
      (-1:ℂ)^m*2*(z*P s (m+1) z*P t m (z^2) - z^2*P s (m+1) (z^2)*P t m z) := by
  open DiatomicPencil DiatomicDisc in
    have hs : z+z^2= -1 := by linear_combination hz
    have hp : z*z^2=1 := by linear_combination (z-1)*hz
    have e:=sumBoard h m z (z^2) hs hp
    rw [←parity] at e
    exact e
