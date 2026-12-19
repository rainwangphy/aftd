import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_even_discriminant

Topic: elementary_number_theory   Node: 6f27a577a454

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Proposed step toward stern_diatomic_filtered_dyadic_nonvanishing, also needed to descend the filtered factor in the shift-one sum.

Write H(r,n) for the determinant over the rationals of the order-n Hankel matrix with entry s(i+j+r) at zero-based indices i,j, for the diatomic sequence s. Let T(r,n) be the corresponding determinant for t(j)=s(j)+s(j+1)+s(j+2). Let U be the corresponding determinant for u(j)=t(j)+t(j+1)+t(j+2). For every natural h and every m ≥ 1, T(2h,2m) = (−1)^m (T(h,m)^2 − 4 H(h,m+1) U(h,m−1)), with order-zero determinant 1.
-/

set_option maxHeartbeats 4400000
set_option maxRecDepth 3500

namespace DiatomicDisc
noncomputable section
open Matrix LUMoment Filter Topology
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
variable {n : ℕ}
def left : Mat 2 2 := !![1,0;1,1]
def right : Mat 2 2 := !![1,1;0,1]
def vec (a : ℂ) : Mat 1 2 := !![a,1]
def small (A : Mat 2 2) := leftᵀ*A*right+rightᵀ*A*left
def simple (a b : ℂ) (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) :=
  fromBlocks (vec a * A * (vec b)ᵀ) (vec a * B) (Bᵀ*(vec b)ᵀ) C
def border (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) :=
  fromBlocks A B Bᵀ C
def cross (C : Mat n n) := fromBlocks 0 C C 0
def large (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) :=
  fromBlocks (small A)
    (fromCols (rightᵀ * B) (leftᵀ * B))
    (fromRows (Bᵀ * right) (Bᵀ * left))
    (cross C)

lemma scalar (a b : ℂ) (hs : a+b=1) (hp : a*b=1) (A : Mat 2 2) (ha : Aᵀ=A) :
    (small A).det=4*A.det - (vec a * A * (vec b)ᵀ).det^2 := by
  have e : A 1 0=A 0 1 := congrFun (congrFun ha 0) 1
  have f : (vec a * A * (vec b)ᵀ).det=A 0 0 + A 0 1 + A 1 1 := by
    simp only [Matrix.det_fin_one,Matrix.mul_apply,Fin.sum_univ_two,transpose_apply]
    simp [vec,e]
    linear_combination A 0 0*hp + A 0 1*hs
  rw [f,small]
  simp [Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,left,right,e]
  ring

lemma detCross (C : Mat n n) [Invertible C] :
    (cross C).det=(-1:ℂ)^n*C.det^2 := by
  let P := fromBlocks (1 : Mat n n) (0 : Mat n n) (1 : Mat n n) (1 : Mat n n)
  have h : (cross C)*P=fromBlocks C C C 0 := by
    simp [cross,P,fromBlocks_multiply]
  have e := congrArg Matrix.det h
  rw [det_mul,det_fromBlocks₁₁ C C C 0] at e
  simp [P,det_fromBlocks_zero₁₂,invOf_mul_self,mul_invOf_self,Matrix.det_neg] at e
  rw [e]
  ring


def middle (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) := A-B*C⁻¹*Bᵀ

lemma midSymm (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) (ha : Aᵀ=A) (hc : Cᵀ=C) :
    (middle A B C)ᵀ=middle A B C := by
  simp only [middle,transpose_sub,transpose_mul,transpose_transpose,transpose_nonsing_inv,ha,hc,
    Matrix.mul_assoc]

lemma largeDet (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n) [Invertible C] :
    (large A B C).det=(-1:ℂ)^n*C.det^2*(small (middle A B C)).det := by
  letI : Invertible (cross C) := {
    invOf:=cross (⅟C)
    invOf_mul_self:=by simp [cross,fromBlocks_multiply,invOf_mul_self,fromBlocks_one]
    mul_invOf_self:=by simp [cross,fromBlocks_multiply,mul_invOf_self,fromBlocks_one] }
  have e : ⅟(cross C)=cross C⁻¹ := congrArg cross (invOf_eq_nonsing_inv C)
  rw [large,det_fromBlocks₂₂,detCross,e,cross,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  congr 2
  simp only [small,middle,add_zero,Matrix.mul_zero,zero_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel


lemma regular (a b : ℂ) (hs : a+b=1) (hp : a*b=1)
    (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n)
    (ha : Aᵀ=A) (hc : Cᵀ=C) [Invertible C] :
    (large A B C).det=(-1:ℂ)^(n+1)*
      ((simple a b A B C).det^2-4*(border A B C).det*C.det) := by
  have e : (simple a b A B C).det=C.det*(vec a * middle A B C * (vec b)ᵀ).det := by
    rw [simple,det_fromBlocks₂₂,invOf_eq_nonsing_inv]
    simp only [middle,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have f : (border A B C).det=C.det*(middle A B C).det := by
    rw [border,det_fromBlocks₂₂,invOf_eq_nonsing_inv,middle]
  rw [largeDet,e,f,scalar a b hs hp _ (midSymm A B C ha hc),pow_succ]
  ring


lemma identity (a b : ℂ) (hs : a+b=1) (hp : a*b=1)
    (A : Mat 2 2) (B : Mat 2 n) (C : Mat n n)
    (ha : Aᵀ=A) (hc : Cᵀ=C) :
    (large A B C).det=(-1:ℂ)^(n+1)*
      ((simple a b A B C).det^2-4*(border A B C).det*C.det) := by
  let R := fun z : ℂ => z • (1 : Mat n n) + C
  have cr : Continuous R := by unfold R;fun_prop
  let F := fun z => (large A B (R z)).det
  let G := fun z => (-1:ℂ)^(n+1)*
      ((simple a b A B (R z)).det^2-4*(border A B (R z)).det*(R z).det)
  have f : Continuous F := by
    apply Continuous.matrix_det
    apply Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
    exact Continuous.matrix_fromBlocks continuous_const cr cr continuous_const
  have g : Continuous G := by
    have s : Continuous fun z => (simple a b A B (R z)).det := by
      apply Continuous.matrix_det
      exact Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const cr
    have t : Continuous fun z => (border A B (R z)).det := by
      apply Continuous.matrix_det
      exact Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const cr
    exact continuous_const.mul ((s.pow 2).sub ((continuous_const.mul t).mul cr.matrix_det))
  have he : F =ᶠ[𝓝[≠] (0:ℂ)] G := by
    have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ spectrum ℂ (-C) :=
      (Matrix.finite_spectrum (-C)).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite _)
    filter_upwards [hn] with z hz
    have e : IsUnit (R z) := by
      simpa [Algebra.algebraMap_eq_smul_one,R] using spectrum.notMem_iff.mp hz
    letI := e.invertible
    exact regular a b hs hp A B (R z) ha (by simp [R,hc])
  have hz : F 0=G 0 :=
    tendsto_nhds_unique_of_eventuallyEq (f.continuousWithinAt) (g.continuousWithinAt) he
  simpa [F,G,R] using hz



variable {d : ℕ}
def liftV (a : Fin (d+1) → ℂ) (F : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i<d then F i else ∑ k, a k * F (i-d+k.val)
def changeMat (a : Fin (d+1) → ℂ) (n : ℕ) : Mat n n :=
  Matrix.of fun i j => liftV a (fun x => if x=j.val then 1 else 0) i.val

lemma detChange (a : Fin (d+1) → ℂ) (ha : a (Fin.last d)=1) (n : ℕ) :
    (changeMat a n).det=1 := by
  have tr : (changeMat a n).IsLowerTriangular := by
    intro i j e
    change i.val<j.val at e
    simp only [changeMat,Matrix.of_apply,liftV]
    split
    · exact if_neg (by omega)
    exact Finset.sum_eq_zero (fun k _=>by rw [if_neg (by omega),mul_zero])
  rw [Matrix.det_of_isLowerTriangular _ tr]
  apply Finset.prod_eq_one
  intro i _
  simp only [changeMat,Matrix.of_apply,liftV]
  split
  · simp
  rw [Finset.sum_eq_single (Fin.last d)]
  · rw [ha,Fin.val_last,if_pos (by omega),one_mul]
  · intro k _ e
    have he : k.val≠d := fun b => e (Fin.ext b)
    rw [if_neg (by omega),mul_zero]
  simp

lemma applyChange (a : Fin (d+1) → ℂ) (f : ℕ → ℂ) (i : Fin n) :
    (∑ j : Fin n,changeMat a n i j * f j.val)=liftV a f i.val := by
  have e (x : ℕ) (hx : x<n) :
      (∑ j : Fin n,(if x=j.val then (1:ℂ) else 0)*f j.val)=f x := by
    rw [Finset.sum_eq_single (⟨x,hx⟩:Fin n)]
    · simp
    · intro b _ h
      rw [if_neg (fun c =>h (Fin.ext c.symm)),zero_mul]
    simp
  simp only [changeMat,Matrix.of_apply,liftV]
  split_ifs
  · exact e _ i.isLt
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _=>?_)
  rw [←Finset.mul_sum,e _ (by omega)]



def grid (a b : Fin (d+1) → ℂ) (f : ℕ→ℂ) (h i j : ℕ) :=
  liftV a (fun k=> liftV b (fun l=> f (k+l+h)) j) i

lemma transform (a b : Fin (d+1) → ℂ) (ha : a (Fin.last d)=1) (hb : b (Fin.last d)=1)
    (f : ℕ → ℂ) (h n : ℕ) :
    (hankel f h n).det =
      (Matrix.of (fun i j : Fin n=>grid a b f h i.val j.val)).det := by
  have e : changeMat a n * (hankel f h n * (changeMat b n)ᵀ) =
      Matrix.of (fun i j : Fin n=>grid a b f h i.val j.val) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.of_apply,grid,←applyChange a _ i]
    refine Finset.sum_congr rfl fun k _ => congrArg (_*·) ?_
    rw [Matrix.mul_apply,←applyChange b _ j]
    exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
  rw [←e,det_mul,det_mul,det_transpose,detChange a ha,detChange b hb,mul_one,one_mul]

def space (d n : ℕ) : Fin d ⊕ Fin n ≃ Fin (n+d) :=
  Equiv.ofBijective (Sum.elim (fun i=>⟨i.val,by omega⟩) (fun j=>⟨j.val+d,by omega⟩)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [add_comm]⟩
    intro i j e
    cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,Fin.mk.injEq] at e
    · exact congrArg Sum.inl (Fin.ext e)
    · omega
    · omega
    exact congrArg Sum.inr (Fin.ext (by omega)))

def par (n : ℕ) : Fin 2 ⊕ (Fin n ⊕ Fin n) ≃ Fin (2*(n+1)) :=
  (Equiv.sumCongr (Equiv.refl _)
      (DiatomicBlocks.split n n (2*n) (by omega) le_rfl (by omega))).trans
    ((space 2 (2*n)).trans (finCongr (by omega)))

def sD (j : ℕ) : ℂ := sternDiatomic j
def tD (j : ℕ) := sD j+sD (j+1)+sD (j+2)
def uD (j : ℕ) := tD j+tD (j+1)+tD (j+2)
def corner (h : ℕ) := hankel sD h 2
def bar (h n : ℕ) : Mat 2 n := Matrix.of fun i j => tD (i.val+j.val+h)
def base (h n : ℕ) := hankel uD h n



lemma flipG (a b : Fin (d+1)→ℂ) (f : ℕ→ℂ) (h i j : ℕ) :
    grid a b f h i j = grid b a f h j i := by
  simp only [grid,liftV]
  split_ifs
  · rw [Nat.add_comm i j]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm i]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm _ j]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.add_comm (i-d+l.val) (j-d+k.val),mul_left_comm]

def tri (z : ℂ) : Fin 3 → ℂ := ![1,z,1]
def twice (z : ℂ) (f : ℕ→ℂ) (i : ℕ) := f i+z*f (i+1)+f (i+2)
lemma three (z : ℂ) (f : ℕ → ℂ) (k : ℕ) :
    liftV (tri z) f (k+2)=f k+z*f (k+1)+f (k+2) := by
  simp [liftV,tri,Fin.sum_univ_three,add_assoc]
lemma bare (a b : Fin (d+1)→ℂ) (f : ℕ→ℂ) (h : ℕ) (i j : Fin d) :
    grid a b f h i.val j.val=f (i.val+j.val+h) := by
  simp [grid,liftV,i.isLt,j.isLt]
lemma side (z : ℂ) (f : ℕ→ℂ) (h : ℕ) (i : Fin 2) (k : ℕ) :
    grid (tri z) (tri z) f h i.val (k+2)=twice z f (i.val+k+h) := by
  unfold grid
  rw [liftV,if_pos i.isLt,three,twice]
  rw [show i.val+(k+1)+h=i.val+k+h+1 by omega,show i.val+(k+2)+h=i.val+k+h+2 by omega]
lemma deep (z : ℂ) (f : ℕ→ℂ) (h i j : ℕ) :
    grid (tri z) (tri z) f h (i+2) (j+2)=twice z (twice z f) (i+j+h) := by
  have e (k : ℕ) :
      liftV (tri z) (fun l=>f (k+l+h)) (j+2)=twice z f (k+j+h) := by
    rw [three,twice,show k+(j+1)+h=k+j+h+1 by omega,
      show k+(j+2)+h=k+j+h+2 by omega]
  rw [grid,three,e,e,e,
    show i+1+j+h=i+j+h+1 by omega, show i+2+j+h=i+j+h+2 by omega]
  rfl

lemma detBorder (h n : ℕ) :
    (hankel sD h (n+2)).det=(border (corner h) (bar h n) (base h n)).det := by
  have eq : twice 1 sD=tD := by funext i;simp [twice,tD]
  have et : twice 1 tD=uD := by funext i;simp [twice,uD]
  rw [transform (tri 1) (tri 1) rfl rfl,←det_submatrix_equiv_self (space 2 n)]
  congr 1
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact bare _ _ _ _ i j
    | inr j => exact (side _ _ _ i j.val).trans (congrFun eq _)
  | inr i =>
    cases j with
    | inl j =>
      exact (flipG _ _ _ _ _ _).trans ((side _ _ _ j i.val).trans (congrFun eq _))
    | inr j =>
      change grid (tri 1) (tri 1) sD h (i.val+2) (j.val+2)=uD (i.val+j.val+h)
      rw [deep,eq,et]



def pairC (a : ℂ) : Fin 2→ℂ := ![a,1]
lemma pairApply (a : ℂ) (f : ℕ → ℂ) (k : ℕ) :
    liftV (pairC a) f (k+1)=a*f k+f (k+1) := by
  simp [liftV,pairC,Fin.sum_univ_two]

lemma pairSide (a b : ℂ) (h j : ℕ) :
    grid (pairC a) (pairC b) tD h 0 (j+1) = b*tD (j+h)+tD (j+h+1) := by
  unfold grid
  rw [liftV,if_pos (by decide),pairApply]
  simp only [zero_add,show j+1+h=j+h+1 by omega]

lemma detSimple (a b : ℂ) (hs : a+b=1) (hp : a*b=1) (h n : ℕ) :
    (hankel tD h (n+1)).det=(simple a b (corner h) (bar h n) (base h n)).det := by
  rw [transform (pairC b) (pairC a) rfl rfl,←det_submatrix_equiv_self (space 1 n)]
  congr 1
  ext i j
  cases i with
  | inl i =>
    fin_cases i
    cases j with
    | inl j =>
      fin_cases j
      change tD (0+0+h)=(vec a * corner h * (vec b)ᵀ) 0 0
      simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply]
      simp [tD,vec,corner,hankel,
        show 1+h=h+1 by omega,show 1+1+h=h+2 by omega]
      linear_combination -sD h*hp - sD (h+1)*hs
    | inr j =>
      change grid (pairC b) (pairC a) tD h 0 (j.val+1)=(vec a * bar h n) 0 j
      rw [pairSide]
      simp [vec,bar,Matrix.mul_apply,Fin.sum_univ_two,show 1+j.val+h=j.val+h+1 by omega]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j
      change grid (pairC b) (pairC a) tD h (i.val+1) 0=((bar h n)ᵀ*(vec b)ᵀ) i 0
      rw [flipG,pairSide]
      simp [vec,bar,Matrix.mul_apply,Fin.sum_univ_two,show 1+i.val+h=i.val+h+1 by omega,mul_comm]
    | inr j =>
      change grid (pairC b) (pairC a) tD h (i.val+1) (j.val+1)=uD (i.val+j.val+h)
      rw [grid,pairApply,pairApply,pairApply,uD,show i.val+1+j.val+h=i.val+j.val+h+1 by omega,
        show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega,
        show i.val+1+(j.val+1)+h=i.val+j.val+h+2 by omega]
      linear_combination tD (i.val+j.val+h)*hp + tD (i.val+j.val+h+1)*hs



lemma evS (i : ℕ) : sD (2*i)=sD i := congrArg Nat.cast (stern_diatomic_double_pair i).1
lemma odS (i : ℕ) : sD (2*i+1)=sD i+sD (i+1) := by
  rw [sD,(stern_diatomic_double_pair i).2,Nat.cast_add]; rfl

lemma evT (i : ℕ) : tD (2*i)=2*(sD i+sD (i+1)) := by
  rw [tD,show 2*i+2=2*(i+1) by omega,evS,odS,evS]
  ring
lemma odT (i : ℕ) : tD (2*i+1)=sD i+3*sD (i+1)+sD (i+2) := by
  rw [tD,show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega,odS,evS,odS]
  ring

lemma evJ (i : ℕ) : twice (-1) tD (2*i) = tD i := by
  rw [twice,show 2*i+2=2*(i+1) by omega,evT,odT,evT,tD]
  ring
lemma odJ (i : ℕ) : twice (-1) tD (2*i+1) = tD i+tD (i+1) := by
  rw [twice,show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega,odT,evT,odT,tD,tD]
  ring
lemma evU (i : ℕ) : twice (-1) (twice (-1) tD) (2*i) = 0 := by
  rw [twice,show 2*i+2=2*(i+1) by omega,evJ,odJ,evJ]
  ring
lemma odU (i : ℕ) : twice (-1) (twice (-1) tD) (2*i+1) = uD i := by
  rw [twice,show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega,odJ,evJ,odJ,uD]
  ring

lemma cap (h : ℕ) (i j : Fin 2) :
    tD (i.val+j.val+2*h)=small (corner h) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [small,Matrix.mul_apply,Fin.sum_univ_two,left,right,corner,hankel,
      show 1+h=h+1 by omega,show 2+h=h+2 by omega,
      show 1+2*h=2*h+1 by omega,show 2+2*h=2*(h+1) by omega,evT,odT] <;> ring

abbrev two (n : ℕ) := Fin n ⊕ Fin n
def inner (i : two n) : ℕ := Sum.elim (fun k:Fin n=>2*k.val) (fun k:Fin n=>2*k.val+1) i
def band (h n : ℕ) := fromCols (rightᵀ * bar h n) (leftᵀ * bar h n)

lemma capSide (h : ℕ) (i : Fin 2) (j : two n) :
    twice (-1) tD (i.val+inner j+2*h) = band h n i j := by
  cases j with
  | inl j =>
    fin_cases i <;> simp only [Fin.val_mk]
    · rw [show 0+inner (.inl j)+2*h=2*(j.val+h) by simp [inner];omega,evJ]
      simp [band,right,bar,Matrix.mul_apply,Fin.sum_univ_two]
    · rw [show 1+inner (.inl j)+2*h=2*(j.val+h)+1 by simp [inner];omega,odJ]
      simp [band,right,bar,Matrix.mul_apply,Fin.sum_univ_two,show 1+j.val+h=j.val+h+1 by omega]
  | inr j =>
    fin_cases i <;> simp only [Fin.val_mk]
    · rw [show 0+inner (.inr j)+2*h=2*(j.val+h)+1 by simp [inner];omega,odJ]
      simp [band,left,bar,Matrix.mul_apply,Fin.sum_univ_two,show 1+j.val+h=j.val+h+1 by omega]
    · rw [show 1+inner (.inr j)+2*h=2*(j.val+h+1) by simp [inner];omega,evJ]
      simp [band,left,bar,Matrix.mul_apply,Fin.sum_univ_two,show 1+j.val+h=j.val+h+1 by omega]



lemma capBottom (h : ℕ) (i j : two n) :
    twice (-1) (twice (-1) tD) (inner i+inner j+2*h) = cross (base h n) i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [show inner (.inl i)+inner (.inl j)+2*h=2*(i.val+j.val+h) by simp [inner];omega,evU]
      rfl
    | inr j =>
      rw [show inner (.inl i)+inner (.inr j)+2*h=2*(i.val+j.val+h)+1 by simp [inner];omega,odU]
      rfl
  | inr i =>
    cases j with
    | inl j =>
      rw [show inner (.inr i)+inner (.inl j)+2*h=2*(i.val+j.val+h)+1 by simp [inner];omega,odU]
      rfl
    | inr j =>
      rw [show inner (.inr i)+inner (.inr j)+2*h=2*(i.val+j.val+h+1) by simp [inner];omega,evU]
      rfl

lemma detLarge (h n : ℕ) :
    (hankel tD (2*h) (2*(n+1))).det=(large (corner h) (bar h n) (base h n)).det := by
  rw [transform (tri (-1)) (tri (-1)) rfl rfl,←det_submatrix_equiv_self (par n)]
  congr 1
  ext i j
  have e (k : two n) : ((par n) (.inr k)).val=inner k+2 := by cases k <;> rfl
  have g (k : Fin 2) : ((par n) (.inl k)).val=k.val := rfl
  simp only [submatrix_apply,Matrix.of_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [g,g,bare,cap];rfl
    | inr j => rw [g,e,side,capSide];rfl
  | inr i =>
    cases j with
    | inl j =>
      rw [e,g,flipG,side,capSide]
      cases i <;> simp [band,large,Matrix.mul_apply,mul_comm]
    | inr j => rw [e,e,deep,capBottom];rfl

lemma choosePair : ∃ a b : ℂ, a+b=1 ∧ a*b=1 := by
  let w := Complex.I * (Real.sqrt 3 : ℂ)
  have e : w^2=(-3:ℂ) := by
    rw [show w=Complex.I * (Real.sqrt 3 : ℂ) from rfl,mul_pow,Complex.I_sq,←Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨(1+w)/2,(1-w)/2,by ring,by linear_combination -e/4⟩

lemma conclude (h n : ℕ) :
    (hankel tD (2*h) (2*(n+1))).det=(-1:ℂ)^(n+1)*
    ((hankel tD h (n+1)).det^2-4*(hankel sD h (n+2)).det*(hankel uD h n).det) := by
  obtain ⟨a,b,hs,hp⟩:=choosePair
  rw [detLarge,detBorder,detSimple a b hs hp]
  apply identity a b hs hp
  · ext i j
    change sD (j.val+i.val+h)=sD (i.val+j.val+h)
    rw [Nat.add_comm j.val]
  ext i j
  change uD (j.val+i.val+h)=uD (i.val+j.val+h)
  rw [Nat.add_comm j.val]
end
end DiatomicDisc

theorem stern_diatomic_filtered_even_discriminant (h m : ℕ) (hm : 1 ≤ m) :
    let s := fun j => (sternDiatomic j : ℚ)
    let t := fun j => s j + s (j+1) + s (j+2)
    let u := fun j => t j + t (j+1) + t (j+2)
    (LUMoment.hankel t (2*h) (2*m)).det = (-1:ℚ)^m *
      ((LUMoment.hankel t h m).det^2 -
       4*(LUMoment.hankel s h (m+1)).det*(LUMoment.hankel u h (m-1)).det) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  open DiatomicDisc LUMoment in
    intro s t u
    have f (r k : ℕ) : (Rat.castHom ℂ).mapMatrix (hankel s r k) = hankel sD r k := by
      ext i j
      simp [hankel,s,sD]
    have g (r k : ℕ) : (Rat.castHom ℂ).mapMatrix (hankel t r k) = hankel tD r k := by
      ext i j
      simp [hankel,t,s,tD,sD]
    have l (r k : ℕ) : (Rat.castHom ℂ).mapMatrix (hankel u r k) = hankel uD r k := by
      ext i j
      simp [hankel,u,t,s,uD,tD,sD]
    apply (Rat.castHom ℂ).injective
    simp only [map_mul,map_pow,map_sub,map_neg,map_one,map_ofNat,RingHom.map_det,f,g,l]
    exact conclude h n
