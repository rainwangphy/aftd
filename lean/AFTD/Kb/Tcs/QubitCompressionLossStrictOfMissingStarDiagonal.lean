import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# qubit_compression_loss_strict_of_missing_star_diagonal

Topic: quantum   Node: 4f964cab03f7

Provenance: helper lemma. OP-3544, IN-2286. The objective is from arXiv:2612.14414, equation (3). Theorem 1 gives scalar compression through n−2 observables. Proposition 3 gives the commuting obstruction at n−1. Here the critical noncommuting case has one common two-dimensional block and diagonal entries elsewhere. Experiment 69008 tested the construction.

For r at least two, let a finite trace-orthonormal Hermitian family have coordinate set Fin 2 ⊕ Fin r. Every off-diagonal nonzero entry must meet the same pivot in the first pair. Suppose a real vector orthogonal to the diagonals has sum zero, has pivot coordinate −1, has nonnegative sum on the first pair, and has some nonzero component on the remaining r coordinates. Some two-frame then has loss strictly below 2/(r+2).
-/

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def entry (z : ℂ) (b : Fin 2) : ℂ :=
  if b=0 then (Real.sqrt ‖z‖ : ℂ) else z / (Real.sqrt ‖z‖ : ℂ)

lemma e_zero (b : Fin 2) : entry 0 b = 0 := by simp [entry]
lemma e_diag (z : ℂ) (b : Fin 2) :
    conj (entry z b) * entry z b = (‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h,e_zero]
  have t : (Real.sqrt ‖z‖:ℂ) * (Real.sqrt ‖z‖:ℂ) = (‖z‖:ℂ) := by
    rw [← ofReal_mul,Real.mul_self_sqrt (norm_nonneg _)]
  fin_cases b
  · simpa [entry] using t
  · have q : (‖z‖:ℂ)≠0 := by simp [h]
    change conj (z / (Real.sqrt ‖z‖:ℂ)) * (z / (Real.sqrt ‖z‖:ℂ)) = (‖z‖:ℂ)
    rw [map_div₀,conj_ofReal,div_mul_div_comm,t,← normSq_eq_conj_mul_self]
    rw [div_eq_iff q,← ofReal_mul,← sq, Complex.normSq_eq_norm_sq]

lemma e_cross (z : ℂ) : conj (entry z 0) * entry z 1 = z := by
  by_cases h : z=0
  · simp [h,e_zero]
  have p : (Real.sqrt ‖z‖:ℂ)≠0 := ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne'
  simp [entry,p,mul_div_cancel₀]

def total (v : J → ℂ) := ∑ i, ‖v i‖
def rect (v : J → ℂ) : Matrix J (Fin 2) ℂ := Matrix.of fun i j => entry (v i) j
def make (v : J → ℂ) := ((Real.sqrt (total v) : ℂ)⁻¹) • rect v

lemma frame {v : J → ℂ} (p : 0 < total v) (h : ∑ i,v i=0) :
    (make v)ᴴ * make v = 1 := by
  have d : (rect v)ᴴ * rect v = (total v:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have b : ∑ i, conj (entry (v i) 1) * entry (v i) 0 = 0 := by
      have u := congrArg (starRingEnd ℂ) (show ∑ i, conj (entry (v i) 0) * entry (v i) 1 = 0 by
        simpa only [e_cross] using h)
      simpa [map_sum,mul_comm] using u
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rect,Matrix.mul_apply,e_diag,e_cross,total,h,Matrix.one_apply,b]
  have q : (total v : ℂ)≠0 := ofReal_ne_zero.mpr p.ne'
  rw [make,conjTranspose_smul,Complex.star_def,map_inv₀,conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,d,smul_smul,smul_smul,← mul_inv,← ofReal_mul,
    Real.mul_self_sqrt p.le,inv_mul_cancel₀ q,one_smul]

def obs (A : Matrix J J ℂ) (z : J → ℂ) := ∑ i, A i i * z i

lemma traceD (A : Matrix J J ℂ) (z : J → ℂ) :
    (A * Matrix.diagonal z).trace = obs A z := by
  simp [Matrix.trace,obs]

lemma bound (A : K → Matrix J J ℂ) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) (z : J → ℂ) :
    ∑ j,normSq (obs (A j) z) ≤ ∑ i,normSq (z i) := by
  have onA : QSpur.ON A := by
    intro i j
    simp [QSpur.dotR,(ha i).eq,hg,apply_ite Complex.re]
  have u (x : J → ℝ) :
      ∑ j, (∑ i, (A j i i).re * x i)^2 ≤ ∑ i,x i^2 := by
    let Y := Matrix.diagonal fun i => (x i : ℂ)
    have e : QSpur.en Y = ∑ i,x i^2 := by
      simp [QSpur.en_eq,Y,Matrix.diagonal_apply,apply_ite normSq,normSq_ofReal,sq]
    have t (j) : QSpur.dotR Y (A j) = ∑ i, (A j i i).re * x i := by
      rw [QSpur.dot_comm,QSpur.dotR,(ha j).eq,traceD]
      simp [obs,re_sum]
    simpa only [t,e] using qubit_traceless_frame_hilbert_schmidt_bessel A onA Y
  have r := add_le_add (u (fun i => (z i).re)) (u (fun i => (z i).im))
  have ai (j : K) (i : J) : (A j i i).im = 0 := by
    have h : conj (A j i i) = A j i i := congrFun (congrFun (ha j).eq i) i
    have f := congrArg Complex.im h
    rw [conj_im] at f
    linarith
  simpa only [obs,normSq_apply,←sq,re_sum,im_sum,mul_re,mul_im,ai,zero_mul,
    sub_zero,add_zero,sum_add_distrib] using r

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def supported (A : Matrix J J ℂ) (v : J → ℂ) :=
  ∀ i j, v i ≠ 0 → v j ≠ 0 → i ≠ j → A i j = 0

lemma exact_entry {A : Matrix J J ℂ} {v : J → ℂ} (h : supported A v)
    (a b : Fin 2) : ((rect v)ᴴ * A * rect v) a b =
    ∑ i, A i i * (conj (entry (v i) a) * entry (v i) b) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply,rect,Matrix.of_apply,star_def,Matrix.mul_apply,Finset.mul_sum]
  rw [sum_eq_single i]
  · ring
  · intro j _ ne
    by_cases u : v i=0
    · simp [u,e_zero]
    by_cases w : v j=0
    · simp [w,e_zero]
    simp [h i j u w ne.symm]
  · simp

lemma blockloss (Y : Matrix (Fin 2) (Fin 2) ℂ) (h : Y.IsHermitian)
    (d : Y 0 0 = Y 1 1) : QSpur.loss Y = 2*normSq (Y 0 1) := by
  have e : Y 1 0 = conj (Y 0 1) := (congrFun (congrFun h.eq 1) 0).symm
  have t : Y.trace/2=Y 1 1 := by simp [Matrix.trace,Fin.sum_univ_two,d]
  rw [QSpur.loss,QSpur.en_eq]
  simp [QSpur.tl,t,d,e,Fin.sum_univ_two,Matrix.one_apply,two_mul]

lemma loss1 {A : Matrix J J ℂ} (ha : A.IsHermitian) {v : J → ℂ}
    (h : supported A v) :
    QSpur.loss ((make v)ᴴ * A * make v) = 2 * normSq (obs A v) / (total v)^2 := by
  have p : 0 ≤ total v := sum_nonneg fun i _ => norm_nonneg _
  have red : (make v)ᴴ * A * make v =
      (total v:ℂ)⁻¹ • ((rect v)ᴴ * A * rect v) := by
    rw [make,conjTranspose_smul,Complex.star_def,map_inv₀,conj_ofReal,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,← ofReal_mul,Real.mul_self_sqrt p]
  have a : ((make v)ᴴ * A * make v).IsHermitian := by
    change (_ * _ * _)ᴴ=_
    simp [ha.eq,Matrix.mul_assoc]
  have d : ((make v)ᴴ * A * make v) 0 0 = ((make v)ᴴ * A * make v) 1 1 := by
    simp only [red,Matrix.smul_apply,exact_entry h,e_diag]
  rw [blockloss _ a d,red,Matrix.smul_apply,exact_entry h]
  simp only [e_cross,smul_eq_mul,normSq_mul,normSq_inv,normSq_ofReal,obs,div_eq_mul_inv,sq]
  ring

lemma certify (A : K → Matrix J J ℂ) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (v z : J → ℂ) (h : ∀ i, supported (A i) v) (s : ∑ i,v i=0)
    (w : ∀ i, obs (A i) v = obs (A i) z)
    (p : (Fintype.card J:ℝ) * (∑ i,normSq (z i)) < (total v)^2) :
    ∃ Q : Matrix J (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss A Q < 2/(Fintype.card J:ℝ) := by
  have t : 0 ≤ total v := sum_nonneg fun i _ => norm_nonneg _
  have g : 0 ≤ ∑ i,normSq (z i) := sum_nonneg fun i _ => normSq_nonneg _
  have d : 0 < total v := by
    by_contra! e
    rw [le_antisymm e t] at p
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)) g]
  have j : 0 < (Fintype.card J:ℝ) := by
    by_contra! b
    have q : Fintype.card J=0 := by exact_mod_cast le_antisymm b (Nat.cast_nonneg _)
    haveI := Fintype.card_eq_zero_iff.mp q
    simp [total] at d
  refine ⟨make v,frame d s,?_⟩
  rw [QSpur.asSum]
  simp_rw [fun i => loss1 (ha i) (h i),w]
  rw [← sum_div,← mul_sum,div_lt_div_iff₀ (by positivity) j]
  nlinarith [mul_le_mul_of_nonneg_left (bound A ha hg z) j.le]

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

lemma phases (r : ℕ) (hr : 3 ≤ r) :
    ∃ p : Fin r → ℂ, ∑ i,p i = -2 ∧ (∀ i,normSq (p i)=1) ∧ ∃ i,(p i).im ≠ 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases e : r = 3
    · subst r
      let a : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
      have ha : normSq a=1 := by
        simp only [a,normSq_apply]
        nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
      refine ⟨![-1,a,conj a],?_,?_,1,?_⟩
      · norm_num [Fin.sum_univ_succ,Complex.ext_iff,a]
      · intro i
        fin_cases i <;> simp [ha]
      · simp [a]
    by_cases e : r = 4
    · subst r
      refine ⟨![-1,-1,I,-I],?_,?_,2,?_⟩
      · norm_num [Fin.sum_univ_succ,Complex.ext_iff]
      · intro i
        fin_cases i <;> simp
      · simp
    obtain ⟨m,rfl⟩ : ∃ m : ℕ,r=m+2 := ⟨r-2,by omega⟩
    obtain ⟨p,hp,hn,i,hi⟩ := ih m (by omega) (by omega)
    let q : Fin (m+2) → ℂ := Fin.cons (-1) (Fin.cons 1 p)
    refine ⟨q,?_,?_,i.succ.succ,?_⟩
    · simp [q,Fin.sum_univ_succ,hp]
    · intro k
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k <;> simp [q,hn]
    · simpa [q] using hi

lemma tangent {p : ℂ} (hp : normSq p=1) (a : ℝ) :
    1 + a*p.re ≤ ‖p+(a:ℂ)‖ ∧ (a ≠ 0 → p.im ≠ 0 → 1 + a*p.re < ‖p+(a:ℂ)‖) := by
  have h : ‖p+(a:ℂ)‖^2 - (1+a*p.re)^2 = (a*p.im)^2 := by
    rw [Complex.sq_norm,normSq_apply] 
    simp only [add_re,ofReal_re,add_im,ofReal_im,add_zero]
    rw [normSq_apply] at hp
    linear_combination (1-a^2)*hp
  have u := norm_nonneg (p+(a:ℂ))
  constructor
  · nlinarith [sq_nonneg (a*p.im)]
  · intro d e
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero d e)]

lemma long_tail {r : ℕ} (hr : 3 ≤ r) (a : Fin r → ℝ)
    (h : ∑ i,a i ≤ 0) (f : ∃ i,a i ≠ 0) :
    ∃ z : Fin r → ℂ, ∑ i,z i = -2 ∧
      (r:ℝ) + (∑ i,normSq (z i)) < 2 * ∑ i,‖z i + (a i:ℂ)‖ := by
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨p,hp,hn,k,hk⟩ := phases r hr
  obtain ⟨l,hl⟩ := f
  have u (j : Fin r) : ∑ i,p (i+j) = -2 :=
    (Equiv.sum_comp (Equiv.addRight j) p).trans hp
  have m : ∃ j : Fin r, (r:ℝ) < ∑ i,‖p (i+j) + (a i:ℂ)‖ := by
    have b : (∑ i, ∑ j, (1 + a i * (p (i+j)).re)) <
        ∑ i, ∑ j, ‖p (i+j) + (a i:ℂ)‖ := by
      refine sum_lt_sum (fun i _ => sum_le_sum (fun j _ => (tangent (hn _) _).1))
        ⟨l,mem_univ _,sum_lt_sum (fun j _ => (tangent (hn _) _).1) ?_⟩
      refine ⟨k-l,mem_univ _,?_⟩
      rw [add_sub_cancel]
      exact (tangent (hn k) _).2 hl hk
    have g (i : Fin r) : (∑ j,(p (i+j)).re) = -2 := by
      rw [← re_sum,show ∑ j,p (i+j) = -2 from
        (Equiv.sum_comp (Equiv.addLeft i) p).trans hp]
      norm_num
    simp only [sum_add_distrib,← mul_sum,g,← sum_mul,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at b
    rw [sum_comm (f:=fun i j => ‖p (i+j) + (a i:ℂ)‖)] at b
    by_contra! no
    have e := sum_le_sum (s:=univ) (fun j _ => no j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    linarith
  obtain ⟨j,hj⟩ := m
  refine ⟨fun i => p (i+j),u j,?_⟩
  simp only [hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith

end
end QBlockFrame

namespace QBlockFrame
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

lemma gap {a t u v : ℝ} (ht : 0<t) (ht' : t≤1) (ha : t^2≤a^2)
    (hu : u^2=(a-1)^2+t^2) (hv : v^2=(a+1)^2+t^2) (u0 : 0≤u) (v0 : 0≤v) :
    2+t^2 < u+v := by
  have e : 0 < t^4 := by positivity
  have s : t^4 ≤ 1 := pow_le_one₀ ht.le ht' 
  have f : t^8 ≤ t^4 := by nlinarith only [mul_le_mul_of_nonneg_left s e.le,show t^8=t^4*t^4 by ring]
  have l : 0 < 4*a^2*t^2-(1-a^2+t^2)*t^4-t^8/4 := by
    nlinarith only [e,f,mul_le_mul_of_nonneg_right ha (sq_nonneg t),
      mul_le_mul_of_nonneg_right ha e.le]
  have k : (u*v)^2 - (1-a^2+t^2+t^4/2)^2 =
      4*a^2*t^2-(1-a^2+t^2)*t^4-t^8/4 := by
    rw [mul_pow,hu,hv]
    ring
  have g : 1-a^2+t^2+t^4/2 < u*v := by
    have b : (1-a^2+t^2+t^4/2)^2 < (u*v)^2 := by linarith only [l,k]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg u0 v0) b
  apply lt_of_pow_lt_pow_left₀ 2 (add_nonneg u0 v0)
  nlinarith only [hu,hv,g]

lemma small_tail (a : Fin 2 → ℝ)
    (h : ∑ i,a i ≤ 0) (f : ∃ i,a i ≠ 0) :
    ∃ z : Fin 2 → ℂ, ∑ i,z i = -2 ∧
      (2:ℝ) + (∑ i,normSq (z i)) < 2 * ∑ i,‖z i + (a i:ℂ)‖ := by
  rw [Fin.sum_univ_two] at h
  rcases h.lt_or_eq with e | e
  · refine ⟨fun _ => -1,by norm_num [Fin.sum_univ_two],?_⟩
    simp only [Fin.sum_univ_two,normSq_neg,normSq_one]
    have u (i : Fin 2) : 1 - a i ≤ ‖-1 + (a i:ℂ)‖ := by
      have b := neg_le_abs (-1 + (a i:ℂ)).re
      have c := b.trans (Complex.abs_re_le_norm _)
      simp at c
      linarith
    linarith [u 0,u 1]
  have b : a 1 = - a 0 := by linarith
  have d : a 0 ≠ 0 := by
    intro y
    obtain ⟨j,hj⟩ := f
    fin_cases j <;> simp [b,y] at hj
  let t := min 1 |a 0|
  have ht : 0<t := lt_min one_pos (abs_pos.mpr d)
  have l : t ≤ 1 := min_le_left _ _
  have s : t^2 ≤ (a 0)^2 := by
    rw [← sq_abs (a 0)]
    exact pow_le_pow_left₀ ht.le (min_le_right _ _) 2
  let u : ℂ := ⟨-1,t⟩
  let v : ℂ := ⟨-1,-t⟩
  have gu : ‖u+(a 0:ℂ)‖^2=(a 0-1)^2+t^2 := by
    simp [u,Complex.sq_norm,normSq_apply];ring
  have gv : ‖v+(a 1:ℂ)‖^2=(a 0+1)^2+t^2 := by
    simp [v,Complex.sq_norm,normSq_apply,b];ring
  have g := gap ht l s gu gv (norm_nonneg _) (norm_nonneg _)
  refine ⟨![u,v],?_,?_⟩
  · norm_num [Fin.sum_univ_two,u,v,Complex.ext_iff]
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    have h₁ : normSq u=1+t^2 := by simp [u,normSq_apply,sq]
    have h₂ : normSq v=1+t^2 := by simp [v,normSq_apply,sq]
    linarith

end
end QBlockFrame

namespace QBlockFrame
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open Matrix Complex Finset in
lemma star
    {r : ℕ} (hr : 2 ≤ r) {K : Type} [Fintype K] [DecidableEq K]
    (A : K → Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (b : Fin 2)
    (hs : ∀ k i j, i ≠ Sum.inl b → j ≠ Sum.inl b → i ≠ j → A k i j = 0)
    (w : (Fin 2 ⊕ Fin r) → ℝ) (hw : ∑ i,w i = 0)
    (hw₀ : w (Sum.inl b) = -1)
    (hw₁ : 0 ≤ ∑ i : Fin 2,w (Sum.inl i))
    (hf : ∃ i : Fin r, w (Sum.inr i) ≠ 0)
    (hm : ∀ k, ∑ i, A k i i * (w i:ℂ) = 0) :
    ∃ Q : Matrix (Fin 2 ⊕ Fin r) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss A Q < 2 / ((r:ℝ)+2) := by
  let a := fun i : Fin r => w (Sum.inr i)
  have h : ∑ i,a i ≤ 0 := by
    unfold a
    rw [Fintype.sum_sum_type] at hw
    linarith
  obtain ⟨p,hp,d⟩ : ∃ p : Fin r → ℂ, ∑ i,p i = -2 ∧
      (r:ℝ) + (∑ i,normSq (p i)) < 2 * ∑ i,‖p i + (a i:ℂ)‖ := by
    by_cases he : r=2
    · subst r
      simpa using small_tail a h hf
    · exact long_tail (by omega) a h hf
  let z : (Fin 2 ⊕ Fin r) → ℂ := Sum.elim (fun _ => 1) p
  let v := fun i => z i + (w i:ℂ)
  have h0 : v (Sum.inl b) = 0 := by simp [v,z,hw₀]
  have sv : ∑ i,v i = 0 := by
    have sz : ∑ i,z i = 0 := by
      norm_num [z,Fintype.sum_sum_type,Fin.sum_univ_two,hp]
    rw [show ∑ i,v i = (∑ i,z i) + ∑ i,(w i:ℂ) from sum_add_distrib,sz,← ofReal_sum,hw]
    simp
  have support (k : K) : supported (A k) v := by
    intro i j hi hj
    exact hs k i j (fun e => hi (e ▸ h0)) (fun e => hj (e ▸ h0))
  have eq (k : K) : obs (A k) v = obs (A k) z := by
    simp [obs,v,mul_add,sum_add_distrib,hm]
  have card : (Fintype.card (Fin 2 ⊕ Fin r):ℝ) = (r:ℝ)+2 := by simp [add_comm]
  have big : (Fintype.card (Fin 2 ⊕ Fin r):ℝ) * (∑ i,normSq (z i)) < (total v)^2 := by
    rw [card]
    have sub : (r:ℝ)+2 + (∑ i,normSq (z i)) < 2 * total v := by
      have bound1 : 2 ≤ ∑ i : Fin 2,‖v (Sum.inl i)‖ := by
        refine le_trans ?_ (sum_le_sum (fun i _ => Complex.re_le_norm _))
        rw [Fin.sum_univ_two] at hw₁
        simp [v,z,sum_add_distrib]
        <;> linarith
      have tot : total v = (∑ i : Fin 2, ‖v (Sum.inl i)‖) + ∑ i,‖p i + (a i:ℂ)‖ := by
        rw [total,Fintype.sum_sum_type]
        rfl
      have ns : ∑ i,normSq (z i) = 2+(∑ i,normSq (p i)) := by
        simp [z,Fintype.sum_sum_type]
      rw [ns,tot]
      linarith
    nlinarith only [mul_lt_mul_of_pos_left sub (show 0 < (r:ℝ)+2 by positivity),
      sq_nonneg (total v - ((r:ℝ)+2))]
  simpa only [card] using certify A ha hg v z support sv eq big

end QBlockFrame

open Matrix Complex Finset in
theorem qubit_compression_loss_strict_of_missing_star_diagonal
    {r : ℕ} (hr : 2 ≤ r) {K : Type} [Fintype K] [DecidableEq K]
    (A : K → Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (b : Fin 2)
    (hs : ∀ k i j, i ≠ Sum.inl b → j ≠ Sum.inl b → i ≠ j → A k i j = 0)
    (w : (Fin 2 ⊕ Fin r) → ℝ) (hw : ∑ i,w i = 0)
    (hw₀ : w (Sum.inl b) = -1)
    (hw₁ : 0 ≤ ∑ i : Fin 2,w (Sum.inl i))
    (hf : ∃ i : Fin r, w (Sum.inr i) ≠ 0)
    (hm : ∀ k, ∑ i, A k i i * (w i:ℂ) = 0) :
    ∃ Q : Matrix (Fin 2 ⊕ Fin r) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      qubit_compression_loss A Q < 2 / ((r:ℝ)+2) := by
  exact QBlockFrame.star hr A ha hg b hs w hw hw₀ hw₁ hf hm
