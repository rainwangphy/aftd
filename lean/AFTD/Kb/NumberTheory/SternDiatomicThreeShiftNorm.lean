import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.TT

/-!
# stern_diatomic_three_shift_norm

Topic: elementary_number_theory   Node: 9e0c627cdba1

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.1 (OP-3911). Necessary square condition for zeros of odd shifts, including the two unresolved residue classes at shift one.

Let H(r,n) be the determinant over the integers of the order-n Hankel matrix with entries s(r+i+j) for the diatomic sequence s and indices from 0 to n−1. For all natural numbers h,m and d in {0,1}, four times (−1)^d H(2h,2m+2d) H(2h+2,2m) minus three times H(2h+1,2m+d) squared is the square of an integer.
-/

set_option maxHeartbeats 4600000
set_option maxRecDepth 3200
namespace DiatomicThree
noncomputable section
open Matrix LUMoment
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin (n+2) → ℤ
abbrev Rows (n : ℕ) := Fin n → Row n
def complete (X : Rows n) (u v : Row n) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ :=
  Matrix.of (Fin.snoc (Fin.snoc X v) u)
def F (X : Rows n) (u v : Row n) := (complete X u v).det
variable (X : Rows n) (u v w : Row n)

@[simp] lemma fixed (i : Fin n) : complete X u v i.castSucc.castSucc = X i := by
  funext j; simp [complete]
@[simp] lemma bottom : complete X u v (Fin.last (n+1)) = u := by
  funext j; simp [complete]
@[simp] lemma above : complete X u v (Fin.last n).castSucc = v := by
  funext j; simp [complete]

lemma upd1 : (complete X u v).updateRow (Fin.last (n+1)) w = complete X w v := by
  ext i j
  refine Fin.lastCases ?_ (fun k=>?_) i
  · simp
  · simp [complete,Matrix.updateRow,Function.update]

lemma upd2 : (complete X u v).updateRow (Fin.last n).castSucc w = complete X u w := by
  ext i j
  refine Fin.lastCases ?_ (fun k=>Fin.lastCases ?_ (fun l=>?_) k) i
  · rw [Matrix.updateRow_ne (by simp [Fin.ext_iff])];simp
  · simp
  · simp [complete,Matrix.updateRow,Function.update]

lemma lin (v : Row n) (i : Fin (n+2)) :
    (complete X u w)ᵀ.cramer v i = ((complete X u w).updateRow i v).det :=
  cramer_transpose_apply _ _ _

def L (w : Row n) : Row n →ₗ[ℤ] ℤ :=
  (LinearMap.proj (Fin.last (n+1))).comp (complete X 0 w)ᵀ.cramer

lemma Lapp : L X w u=F X u w := by
  change (complete X 0 w)ᵀ.cramer u (Fin.last (n+1))=_
  rw [lin,upd1];rfl

lemma sub1 : F X (u-v) w=F X u w-F X v w := by
  simp only [←Lapp,map_sub]

lemma Fself : F X u u = 0 :=
  det_zero_of_row_eq (show Fin.last (n+1) ≠ (Fin.last n).castSucc by simp [Fin.ext_iff])
    (by rw [bottom,above])

lemma add2 : F X u (v+w) = F X u v + F X u w := by
  have e := Matrix.det_updateRow_add (complete X u 0) (Fin.last n).castSucc v w
  rw [upd2,upd2,upd2] at e
  exact e

lemma skew : F X u v = -F X v u := by
  have e:= Fself X (u+v)
  rw [add2,←Lapp,map_add,Lapp,Lapp,←Lapp X (u+v) v,map_add,Lapp,Lapp,Fself,Fself] at e
  linarith



lemma oldzero (i : Fin n) : F X (X i) w = 0 :=
  det_zero_of_row_eq (show Fin.last (n+1) ≠ i.castSucc.castSucc by simp [Fin.ext_iff];omega)
    (by rw [bottom,fixed])

lemma relation (z : Row n) :
    F X u v * F X w z = F X w v * F X u z + F X u w * F X v z := by
  let A:=complete X u v
  let c:=Aᵀ.cramer w
  have e : ∑ i, c i • A i = F X u v • w := by
    have a := mulVec_cramer Aᵀ w
    rw [det_transpose] at a
    refine Eq.trans ?_ a
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,transpose_apply]
    exact Finset.sum_congr rfl fun i _=>mul_comm _ _
  have t := congrArg (L X z) e
  have zz : (∑ i : Fin n,c i.castSucc.castSucc • (L X z (A i.castSucc.castSucc)))=0 :=
    Finset.sum_eq_zero fun i _=>by simp [A,Lapp,oldzero]
  simp only [map_sum,map_smul] at t
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,zz,zero_add] at t
  simp only [c,A,above,bottom,Lapp,lin,upd1,upd2,smul_eq_mul] at t
  exact t.symm.trans (add_comm _ _)

lemma sub2 : F X u (v-w)=F X u v-F X u w := by
  rw [skew,sub1,skew X v,skew X w]; ring

lemma norm (T : Row n → Row n) (sq : ∀ a, T (T a) = T a - a)
    (rot : ∀ a b, F X (T a) (T b)=F X a b) :
    (F X u v - 2*F X u (T v))^2 =
      4*F X u (T u) * F X v (T v) - 3*(F X u v)^2 := by
  have e := relation X u (T u) v (T v)
  have a : F X v (T u) = F X u (T v)-F X u v := by
    rw [←rot v (T u),sq u,sub2,rot,skew X v,skew X (T v) u]
    ring
  rw [a,rot] at e
  linear_combination -4*e
end
end DiatomicThree



namespace DiatomicThree
noncomputable section
open Matrix LUMoment
variable {m : ℕ}
def ev (i : Fin (m+1)) : Fin (2*m+2) := ⟨2*i.val,by omega⟩
def od (i : Fin (m+1)) : Fin (2*m+2) := ⟨2*i.val+1,by omega⟩
def half (i : Fin (2*m+2)) : Fin (m+1) := ⟨i.val/2,by omega⟩
lemma pairs (i : Fin (2*m+2)) : ∃ j, i=ev j ∨ i=od j := by
  refine ⟨half i,?_⟩
  simp only [Fin.ext_iff,ev,od,half]; omega

def T (v : Row (2*m)) (i : Fin (2*m+2)) : ℤ :=
  if i.val%2=0 then v (od (half i)) else v (od (half i))-v (ev (half i))

@[simp] lemma Te (v : Row (2*m)) (i : Fin (m+1)) : T v (ev i) = v (od i) := by
  have q : half (ev i)=i := Fin.ext (by simp [half,ev])
  rw [T,q,if_pos (by simp [ev])]

@[simp] lemma To (v : Row (2*m)) (i : Fin (m+1)) : T v (od i) = v (od i)-v (ev i) := by
  have q : half (od i)=i := Fin.ext (by simp only [half,od]; omega)
  rw [T,q,if_neg (by simp only [od];omega)]

lemma TT (v : Row (2*m)) : T (T v) = T v - v := by
  funext i
  obtain ⟨j,rfl|rfl⟩:=pairs i <;> simp

abbrev Mat (m : ℕ) := Matrix (Fin (2*m+2)) (Fin (2*m+2)) ℤ
def R (m : ℕ) : Mat m := Matrix.of fun i=>T (Pi.single i 1)

lemma VR (v : Row (2*m)) : v ᵥ* R m=T v := by
  funext i
  obtain ⟨j,rfl|rfl⟩:=pairs i
  · simp [vecMul,dotProduct,R,Pi.single_apply]
  simp [vecMul,dotProduct,R,Pi.single_apply,mul_sub,Finset.sum_sub_distrib]

lemma MR (A : Mat m) (i : Fin (2*m+2)) : (A * R m) i = T (A i) := VR _

lemma RM (A : Mat m) (i j : Fin (2*m+2)) : ((R m)ᵀ * A) i j = T (Aᵀ j) i := by
  rw [←VR,Matrix.mul_apply,vecMul,dotProduct]
  simp [mul_comm]

lemma detR (m : ℕ) : (R m).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B:=1-R m)
  rw [Matrix.mul_sub,Matrix.mul_one]
  ext i j
  change R m i j - (R m * R m) i j = _
  rw [MR]
  change T (Pi.single i 1) j - T (T (Pi.single i 1)) j = _
  rw [TT,Pi.sub_apply,sub_sub_cancel]
  simp [Pi.single_apply,Matrix.one_apply,eq_comm]



def s (i : ℕ) := (sternDiatomic i : ℤ)
def val (h n : ℕ) := (hankel s h n).det
def mom (h m i : ℕ) : Row (2*m) := fun j=>s (i+j.val+2*h)
def init (h m : ℕ) : Rows (2*m) := fun i=>mom h m i.val

lemma even (k : ℕ) : s (2*k)=s k := by
  unfold s;rw [(stern_diatomic_double_pair _).1]
lemma odd (k : ℕ) : s (2*k+1)=s k+s (k+1) := by
  unfold s;rw [(stern_diatomic_double_pair _).2,Nat.cast_add]

lemma move (h m i : ℕ) : T (mom h m (2*i))=mom h m (2*i+1) := by
  funext j
  obtain ⟨a,rfl|rfl⟩ := pairs j
  · rw [Te]
    simp only [mom,od,ev]
    congr 1;omega
  rw [To]
  simp only [mom,od,ev]
  rw [show 2*i+(2*a.val+1)+2*h=2*(i+a.val+h)+1 by omega,odd,
      show 2*i+2*a.val+2*h=2*(i+a.val+h) by omega,even,
      show 2*i+1+(2*a.val+1)+2*h=2*(i+a.val+h+1) by omega,even]
  ring

lemma earlyE (h : ℕ) (u v : Row (2*m)) (i : Fin m) :
    complete (init h m) u v (ev i.castSucc) = mom h m (2*i.val) := by
  have e : ev i.castSucc = (⟨2*i.val,by omega⟩:Fin (2*m)).castSucc.castSucc := rfl
  rw [e,fixed];rfl

lemma earlyO (h : ℕ) (u v : Row (2*m)) (i : Fin m) :
    complete (init h m) u v (od i.castSucc) = mom h m (2*i.val+1) := by
  have e : od i.castSucc = (⟨2*i.val+1,by omega⟩:Fin (2*m)).castSucc.castSucc := rfl
  rw [e,fixed];rfl

lemma transform (h m : ℕ) (u v : Row (2*m)) :
    complete (init h m) u v * R m =
      (R m)ᵀ * complete (init h m) (T v) (T v-T u) := by
  have e : ev (Fin.last m) = (Fin.last (2*m)).castSucc := rfl
  have o : od (Fin.last m) = Fin.last (2*m+1) := rfl
  ext i j
  obtain ⟨a,rfl|rfl⟩ := pairs i
  · rw [MR,RM,Te,transpose_apply]
    refine Fin.lastCases ?_ (fun k=>?_) a
    · rw [e,o,above,bottom]
    rw [earlyE,earlyO,move]
  rw [MR,RM,To,transpose_apply,transpose_apply]
  refine Fin.lastCases ?_ (fun k=>?_) a
  · rw [e,o,bottom,bottom,above,Pi.sub_apply,sub_sub_cancel]
  rw [earlyO,earlyE,earlyO,←move,TT,Pi.sub_apply]

lemma invariant (h m : ℕ) (u v : Row (2*m)) :
    F (init h m) (T u) (T v) = F (init h m) u v := by
  have e := congrArg Matrix.det (transform h m u v)
  rw [det_mul,det_mul,det_transpose,mul_comm (R m).det] at e
  have eq : F (init h m) u v = F (init h m) (T v) (T v - T u) :=
    mul_right_cancel₀ (detR m) e
  rw [eq,sub2,Fself,zero_sub,skew (init h m) (T v),neg_neg]

end
end DiatomicThree



namespace DiatomicThree
noncomputable section
open Matrix LUMoment
variable {n m : ℕ}

lemma expand (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (j : Fin (n+1)) (k : ℤ) (h : A (Fin.last n) = Pi.single j k) :
    A.det=(-1)^(n+j.val)*k*(A.submatrix Fin.castSucc j.succAbove).det := by
  rw [det_succ_row A (Fin.last n),Finset.sum_eq_single j]
  · simp [h]
  · intro i _ ne; simp [h,Pi.single_apply,ne]
  simp

lemma expandL (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : A (Fin.last n) = Pi.single (Fin.last n) 1) :
    A.det=(A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [expand A _ _ h,Fin.val_last,←two_mul,pow_mul]
  norm_num

lemma expandZ (A : Matrix (Fin (2*m+2)) (Fin (2*m+2)) ℤ)
    (h : A (Fin.last (2*m+1)) = Pi.single 0 1) :
    A.det= -(A.submatrix Fin.castSucc Fin.succ).det := by
  rw [expand A _ _ h,Fin.val_zero,add_zero,Fin.succAbove_zero,pow_succ,pow_mul]
  norm_num

def first (m : ℕ) : Row (2*m) := Pi.single 0 1
def last (m : ℕ) : Row (2*m) := Pi.single (Fin.last (2*m+1)) 1

lemma Tfirst (m : ℕ) : T (first m)=Pi.single (od (0:Fin (m+1))) (-1) := by
  funext i
  obtain ⟨j,rfl|rfl⟩:=pairs i <;> simp only [Te,To] <;> simp only [first,Pi.single_apply,Fin.ext_iff,ev,od,
    Fin.val_zero] <;> split_ifs <;> first | contradiction | omega

lemma Tlast (m : ℕ) :
    T (last m)=last m + Pi.single (Fin.last (2*m)).castSucc 1 := by
  funext i
  obtain ⟨j,rfl|rfl⟩:=pairs i <;> simp only [Te,To] <;> simp only [Pi.add_apply,last,Pi.single_apply,
    Fin.ext_iff,ev,od,Fin.val_castSucc,Fin.val_last] <;> split_ifs <;> omega

lemma near (h m : ℕ) :
    F (init h m) (first m) (T (first m))=val (2*h+2) (2*m) := by
  let A := complete (init h m) (first m) (T (first m))
  let B := A.submatrix Fin.castSucc Fin.succ
  have top : A (Fin.last (2*m+1))=Pi.single 0 1 := bottom _ _ _
  have endrow : B (Fin.last (2*m))=Pi.single 0 (-1) := by
    funext j
    dsimp [B,A,submatrix]
    rw [above,Tfirst]
    simp only [Pi.single_apply,Fin.ext_iff,Fin.val_succ,od,Fin.val_zero];split_ifs <;> omega
  have main : B.submatrix Fin.castSucc Fin.succ = hankel s (2*h+2) (2*m) := by
    ext i j
    simp only [B,A,submatrix_apply,fixed,init,mom,hankel,Fin.val_succ]
    congr 1;omega
  change A.det=_
  rw [expandZ A top]
  change -B.det=_
  rw [expand B _ _ endrow,Fin.val_zero,add_zero,Fin.succAbove_zero,main,pow_mul]
  norm_num [val]

lemma far (h m : ℕ) :
    F (init h m) (last m) (T (last m))=val (2*h) (2*m) := by
  let A := complete (init h m) (last m) (T (last m))
  let B := A.submatrix Fin.castSucc Fin.castSucc
  have top : A (Fin.last (2*m+1))=Pi.single (Fin.last (2*m+1)) 1 := bottom _ _ _
  have endrow : B (Fin.last (2*m))=Pi.single (Fin.last (2*m)) 1 := by
    funext j
    change complete (init h m) _ _ (Fin.last (2*m)).castSucc j.castSucc=_
    rw [above,Tlast]
    simp [last,Pi.single_apply]
  have main : B.submatrix Fin.castSucc Fin.castSucc = hankel s (2*h) (2*m) := by
    ext i j
    simp only [B,A,submatrix_apply,fixed,init,mom,hankel,Fin.val_castSucc]
  change A.det=_
  rw [expandL A top]
  change B.det=_
  rw [expandL B endrow,main];rfl



lemma middle (h m : ℕ) :
    F (init h m) (first m) (last m)= -val (2*h+1) (2*m) := by
  let A := complete (init h m) (first m) (last m)
  let B := A.submatrix Fin.castSucc Fin.succ
  have top : A (Fin.last (2*m+1))=Pi.single 0 1 := bottom _ _ _
  have endrow : B (Fin.last (2*m))=Pi.single (Fin.last (2*m)) 1 := by
    funext j
    change complete (init h m) _ _ (Fin.last (2*m)).castSucc j.succ=_
    rw [above]
    simp only [last,Pi.single_apply,Fin.ext_iff,Fin.val_succ,Fin.val_last];split_ifs <;> omega
  have main : B.submatrix Fin.castSucc Fin.castSucc = hankel s (2*h+1) (2*m) := by
    ext i j
    simp only [B,A,submatrix_apply,fixed,init,mom,hankel,Fin.val_castSucc,Fin.val_succ]
    congr 1;omega
  change A.det=_
  rw [expandZ A top]
  change -B.det=_
  rw [expandL B endrow,main];rfl

lemma full (h m : ℕ) :
    F (init h m) (mom h m (2*m)) (T (mom h m (2*m)))= -val (2*h) (2*m+2) := by
  rw [skew,move]
  have e : complete (init h m) (mom h m (2*m+1)) (mom h m (2*m)) =
      hankel s (2*h) (2*m+2) := by
    ext i j
    refine Fin.lastCases ?_ (fun a=>Fin.lastCases ?_ (fun b=>?_) a) i
    · rw [bottom];rfl
    · rw [above];rfl
    rw [fixed];rfl
  rw [F,e];rfl

lemma next (h m : ℕ) :
    F (init h m) (first m) (mom h m (2*m))= -val (2*h+1) (2*m+1) := by
  let A := complete (init h m) (first m) (mom h m (2*m))
  have top : A (Fin.last (2*m+1))=Pi.single 0 1 := bottom _ _ _
  have main : A.submatrix Fin.castSucc Fin.succ = hankel s (2*h+1) (2*m+1) := by
    ext i j
    refine Fin.lastCases ?_ (fun a=>?_) i
    · simp only [A,submatrix_apply,above,mom,hankel,Fin.val_last,Fin.val_succ]
      congr 1;omega
    simp only [A,submatrix_apply,fixed,init,mom,hankel,Fin.val_castSucc,Fin.val_succ]
    congr 1;omega
  change A.det=_
  rw [expandZ A top,main];rfl

end
end DiatomicThree

theorem stern_diatomic_three_shift_norm (h m d : ℕ) (hd : d ≤ 1) :
    let H := fun (r n : ℕ) => (LUMoment.hankel (fun j => (sternDiatomic j : ℤ)) r n).det
    ∃ z : ℤ, z^2 =
      4*(-1:ℤ)^d * H (2*h) (2*m+2*d) * H (2*h+2) (2*m) - 3*H (2*h+1) (2*m+d)^2 := by
  change ∃ z : ℤ, z^2 =
    4*(-1:ℤ)^d * DiatomicThree.val (2*h) (2*m+2*d) * DiatomicThree.val (2*h+2) (2*m)
      - 3*DiatomicThree.val (2*h+1) (2*m+d)^2
  have step (v : DiatomicThree.Row (2*m)) := DiatomicThree.norm (DiatomicThree.init h m)
    (DiatomicThree.first m) v DiatomicThree.T DiatomicThree.TT (DiatomicThree.invariant h m)
  have e : d=0 ∨ d=1 := by omega
  rcases e with rfl|rfl
  · have k := step (DiatomicThree.last m)
    rw [DiatomicThree.middle,DiatomicThree.near,DiatomicThree.far] at k
    refine ⟨_, k.trans ?_⟩
    simp only [mul_zero,add_zero,pow_zero]
    ring
  have k := step (DiatomicThree.mom h m (2*m))
  rw [DiatomicThree.next,DiatomicThree.near,DiatomicThree.full] at k
  refine ⟨_, k.trans ?_⟩
  simp only [mul_one,pow_one]
  ring
