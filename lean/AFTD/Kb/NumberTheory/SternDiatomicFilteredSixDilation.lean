import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredDilationValuation
import AFTD.Kb.NumberTheory.SternDiatomicExponentPencil
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicEvenNorm
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_six_dilation

Topic: elementary_number_theory   Node: 279d6752eae3

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and checks bounded dyadic shifts. Computes the exact 2-adic valuation 4·2^a of the half-filter determinant at shift 2^(a+5+4k) and order 6·2^a, a family singular modulo two at every scale.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). Let b(j) be DiatomicBinary.half j, the natural number (s(j)+s(j+1)+s(j+2))/2. Write H(f,h,n) for LUMoment.hankel f h n, the square matrix of size n with entry f(h+i+j) at zero-based row i and column j. For every pair of natural numbers a and k there is an integer z not divisible by two such that, casting b into the integers, det H(b,2^(a+5+4k),2^a·6) = 2^(4·2^a) · z.
-/

namespace DiatomicSeed
open Matrix DiatomicLift DiatomicScale
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600

def L : Mat 6 := !![3,3,0,1,1,0;2,5,1,0,1,1;0,2,0,0,0,0;
  2,2,0,0,0,0;4,1,0,1,0,1;1,4,1,0,1,0]
def J : Mat 6 := !![4,0,2,0,1,0;0,4,2,2,2,1;0,0,2,2,3,2;
  0,0,0,2,2,3;0,0,0,0,1,2;0,0,0,0,0,1]

lemma jdet : J.det=64 := by
  have h : J.BlockTriangular id := by
    change ∀ i j : Fin 6, j < i → J i j=0
    intro i j; fin_cases i <;> fin_cases j <;> decide
  rw [det_of_isUpperTriangular h]
  simp only [Fin.prod_univ_succ]
  decide

def lap (n : ℕ) (A : Mat (n+1)) (g : Mat n → ℤ) : ℤ :=
  ∑ j, (-1:ℤ)^j.val * A 0 j * g (A.submatrix Fin.succ j.succAbove)
def det3 (M : Mat 3) := M 0 0*M 1 1*M 2 2 - M 0 0*M 1 2*M 2 1 -
    M 0 1*M 1 0*M 2 2 + M 0 1*M 1 2*M 2 0 + M 0 2*M 1 0*M 2 1 - M 0 2*M 1 1*M 2 0
lemma ldet : L.det=4 := by
  have e3 : (fun A : Mat 3 => A.det) = det3 := by
    funext A
    rw [Matrix.det_fin_three]
    unfold det3
    ring
  have e (n : ℕ) : (fun A : Mat (n+1) => A.det) =
      fun A => lap n A (fun M => M.det) := funext Matrix.det_succ_row_zero
  change (fun A : Mat 6 => A.det) L=4
  rw [e 5,e 4,e 3,e3]
  simp only [lap,Fin.sum_univ_succ]
  decide

abbrev Form (d : ℤ) (X : Mat 6) : Prop :=
  ∀ i j, 4 ∣ X i j ∧ (j ≤ i → 8 ∣ X i j - if i=j then d else 0)
lemma combine {d : ℤ} {X Y : Mat 6} (hx : Form d X) (hy : Form 0 ((4:ℤ) • Y)) (k : ℤ) :
    Form d (X + (4*k) • Y) := by
  rw [mul_comm,mul_smul]
  intro i j
  have p:=hx i j
  have q:=hy i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,ite_self,sub_zero] at *
  refine ⟨dvd_add p.1 (dvd_mul_of_dvd_right q.1 k),fun h => ?_⟩
  rw [add_sub_right_comm]
  exact dvd_add (p.2 h) (dvd_mul_of_dvd_right (q.2 h) k)

lemma take {X : Mat 6} {d : ℤ} (h : Form (4*d) X) :
    ∃ V : Mat 6, X=(4:ℤ) • V ∧ ∀ i j, j ≤ i → 2 ∣ V i j - if i=j then d else 0 := by
  choose v hv using (fun i j => (h i j).1)
  refine ⟨of v,?_,?_⟩
  · ext i j
    exact hv i j
  intro i j he
  change 2 ∣ v i j - if i=j then d else 0
  have p:=(h i j).2 he
  rw [hv] at p
  split_ifs at p ⊢ <;> omega

def row0 : Fin 13 → ℤ := ![0,1,1,2,1,3,2,3,1,4,3,5,2]
def row1 : Fin 13 → ℤ := ![1,6,5,9,4,11,7,10,3,11,8,13,5]

lemma data : (∀ j : Fin 13, s j.val=row0 j) ∧
    (∀ j : Fin 13, s (j.val+32)=row1 j) := by

  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩:=DiatomicBlocks.small
  have v9 : sternDiatomic 9 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v4,v5] using (stern_diatomic_double_pair 4).2
  have v10 : sternDiatomic 10 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v5] using (stern_diatomic_double_pair 5).1
  have v11 : sternDiatomic 11 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v5,v6] using (stern_diatomic_double_pair 5).2
  have v12 : sternDiatomic 12 = 2 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v6] using (stern_diatomic_double_pair 6).1
  have v13 : sternDiatomic 13 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v6,v7] using (stern_diatomic_double_pair 6).2
  have v14 : sternDiatomic 14 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v7] using (stern_diatomic_double_pair 7).1
  have v15 : sternDiatomic 15 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v7,v8] using (stern_diatomic_double_pair 7).2
  have v16 : sternDiatomic 16 = 1 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v8] using (stern_diatomic_double_pair 8).1
  have v17 : sternDiatomic 17 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v8,v9] using (stern_diatomic_double_pair 8).2
  have v18 : sternDiatomic 18 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v9] using (stern_diatomic_double_pair 9).1
  have v19 : sternDiatomic 19 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v9,v10] using (stern_diatomic_double_pair 9).2
  have v20 : sternDiatomic 20 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v10] using (stern_diatomic_double_pair 10).1
  have v21 : sternDiatomic 21 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v10,v11] using (stern_diatomic_double_pair 10).2
  have v22 : sternDiatomic 22 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v11] using (stern_diatomic_double_pair 11).1
  have v23 : sternDiatomic 23 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v11,v12] using (stern_diatomic_double_pair 11).2
  have v24 : sternDiatomic 24 = 2 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v12] using (stern_diatomic_double_pair 12).1
  have v25 : sternDiatomic 25 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v12,v13] using (stern_diatomic_double_pair 12).2
  have v26 : sternDiatomic 26 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v13] using (stern_diatomic_double_pair 13).1
  have v27 : sternDiatomic 27 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v13,v14] using (stern_diatomic_double_pair 13).2
  have v28 : sternDiatomic 28 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v14] using (stern_diatomic_double_pair 14).1
  have v29 : sternDiatomic 29 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v14,v15] using (stern_diatomic_double_pair 14).2
  have v30 : sternDiatomic 30 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v15] using (stern_diatomic_double_pair 15).1
  have v31 : sternDiatomic 31 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v15,v16] using (stern_diatomic_double_pair 15).2
  have v32 : sternDiatomic 32 = 1 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v16] using (stern_diatomic_double_pair 16).1
  have v33 : sternDiatomic 33 = 6 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v16,v17] using (stern_diatomic_double_pair 16).2
  have v34 : sternDiatomic 34 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v17] using (stern_diatomic_double_pair 17).1
  have v35 : sternDiatomic 35 = 9 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v17,v18] using (stern_diatomic_double_pair 17).2
  have v36 : sternDiatomic 36 = 4 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v18] using (stern_diatomic_double_pair 18).1
  have v37 : sternDiatomic 37 = 11 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v18,v19] using (stern_diatomic_double_pair 18).2
  have v38 : sternDiatomic 38 = 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v19] using (stern_diatomic_double_pair 19).1
  have v39 : sternDiatomic 39 = 10 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v19,v20] using (stern_diatomic_double_pair 19).2
  have v40 : sternDiatomic 40 = 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v20] using (stern_diatomic_double_pair 20).1
  have v41 : sternDiatomic 41 = 11 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v20,v21] using (stern_diatomic_double_pair 20).2
  have v42 : sternDiatomic 42 = 8 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v21] using (stern_diatomic_double_pair 21).1
  have v43 : sternDiatomic 43 = 13 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v21,v22] using (stern_diatomic_double_pair 21).2
  have v44 : sternDiatomic 44 = 5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,v22] using (stern_diatomic_double_pair 22).1

  constructor
  · rintro ⟨j,hj⟩
    interval_cases j <;> simp only [s,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12] <;> rfl
  · rintro ⟨j,hj⟩
    interval_cases j <;> simp only [s,Nat.reduceAdd,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44] <;> rfl

def H (v : Fin 13 → ℤ) (r : ℕ) (hr : r≤2) : Mat 6 :=
  of fun i j => v ⟨i.val+j.val+r,by omega⟩
def T (v : Fin 13 → ℤ) : Mat 6 :=
  of fun i j => (H v 0 (by decide) i j+H v 1 (by decide) i j+H v 2 (by decide) i j)/2

lemma specT (h : ℕ) (v : Fin 13 → ℤ) (hv : ∀ j : Fin 13, s (j.val+h)=v j) :
    B h 6=T v := by
  ext i j
  change t (i.val+j.val+h) = (v ⟨i.val+j.val+0,_⟩+v ⟨i.val+j.val+1,_⟩+
    v ⟨i.val+j.val+2,_⟩)/2
  rw [←hv,←hv,←hv]
  dsimp
  have e:=DiatomicLift.two (i.val+j.val+h)
  rw [show i.val+j.val+1+h=i.val+j.val+h+1 by omega,
    show i.val+j.val+2+h=i.val+j.val+h+2 by omega]
  omega

lemma specH (h r : ℕ) (hr : r≤2) (v : Fin 13 → ℤ) (hv : ∀ j : Fin 13, s (j.val+h)=v j) :
    A (h+r) 6=H v r hr := by
  ext i j
  change s (i.val+j.val+(h+r)) = v ⟨i.val+j.val+r,_⟩
  rw [←hv]
  dsimp
  congr 1
  omega

def prod6 (P Q : Mat 6) : Mat 6 := of fun i j =>
  P i 0*Q 0 j+(P i 1*Q 1 j+(P i 2*Q 2 j+(P i 3*Q 3 j+(P i 4*Q 4 j+P i 5*Q 5 j))))
lemma fast (P Q : Mat 6) : P * Q = prod6 P Q := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,prod6,of_apply]
  rfl

lemma formT : Form 4 (L * B 32 6 * J) ∧ Form 0 ((4:ℤ) • (L * B 0 6 * J)) := by
  rw [specT 32 row1 data.2,specT 0 row0 data.1]
  simp only [fast,Form]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
lemma formA : Form 0 (L * A 32 6 * J) ∧ Form 0 ((4:ℤ) • (L * A 0 6 * J)) := by
  rw [specH 32 0 (by decide) row1 data.2,specH 0 0 (by decide) row0 data.1]
  simp only [fast,Form]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
lemma formD : Form 0 (L * A 33 6 * J) ∧ Form 0 ((4:ℤ) • (L * A 1 6 * J)) := by
  rw [specH 32 1 (by decide) row1 data.2,specH 0 1 (by decide) row0 data.1]
  simp only [fast,Form]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

lemma move (k j : ℕ) (hj : j≤32) : s (j+2^(5+4*k))=s (j+32)+(4*(k:ℤ))*s j := by
  have e:=DiatomicWhole.affine 5 j (4*k) hj
  unfold DiatomicNorm.S at e
  unfold s
  exact_mod_cast e
lemma moved (k : ℕ) :
    B (2^(5+4*k)) 6=B 32 6+(4*(k:ℤ)) • B 0 6 := by
  ext i j
  let p:=i.val+j.val
  let h:=2^(5+4*k)
  change t (p+h)=t (p+32)+4*(k:ℤ)*t (p+0)
  have e:=DiatomicLift.two (p+h)
  rw [show p+h+1=p+1+h by omega,show p+h+2=p+2+h by omega] at e
  have hh : p≤10 := by unfold p; omega
  unfold h at *
  rw [move k p (by omega),move k (p+1) (by omega),move k (p+2) (by omega),
    show p+1+32=p+32+1 by omega,show p+2+32=p+32+2 by omega] at e
  rw [Nat.add_zero]
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination -e + DiatomicLift.two (p+32) + (4*(k:ℤ))*DiatomicLift.two p

lemma movedA (k j : ℕ) (hj : j≤1) :
    A (2^(5+4*k)+j) 6=A (32+j) 6+(4*(k:ℤ)) • A j 6 := by
  ext i l
  change s (i.val+l.val+(2^(5+4*k)+j))=s (i.val+l.val+(32+j))+
    4*(k:ℤ)*s (i.val+l.val+j)
  rw [show i.val+l.val+(2^(5+4*k)+j)=i.val+l.val+j+2^(5+4*k) by omega,
    show i.val+l.val+(32+j)=i.val+l.val+j+32 by omega,move k _ (by omega)]

lemma cert (k : ℕ) :
    Form 4 (L * B (2^(5+4*k)) 6 * J) ∧
    Form 0 (L * A (2^(5+4*k)) 6 * J) ∧
    Form 0 (L * A (2^(5+4*k)+1) 6 * J) := by
  have a:=movedA k 0 (by decide)
  simp only [Nat.add_zero] at a
  rw [moved,a,movedA k 1 le_rfl]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact ⟨combine formT.1 formT.2 k,combine formA.1 formA.2 k,combine formD.1 formD.2 k⟩

lemma value (a k : ℕ) : ∃ z : ℤ, ¬ 2 ∣ z ∧
    (B (2^a * 2^(5+4*k)) (2^a*6)).det = 2^(4*2^a)*z := by
  obtain ⟨b,c,d⟩:=cert k
  obtain ⟨C,hC,r⟩:=take (d:=1) (by simpa using b)
  obtain ⟨U,hU,u⟩:=take (d:=0) (by simpa using c)
  obtain ⟨W,hW,w⟩:=take (d:=0) (by simpa using d)
  have p (i j : Fin 6) (h : j ≤ i) : (C i j:ZMod 2)=if i=j then 1 else 0 := by
    have y:=residue.mpr (r i j h)
    rw [Int.cast_sub,sub_eq_zero] at y
    simpa using y
  simp only [ite_self,sub_zero] at u w
  obtain ⟨z,hz,eq⟩:=stern_diatomic_filtered_dilation_valuation _ _ a L J U W C 4 hC hU hW u w p
  rw [ldet,jdet] at eq
  refine ⟨z,hz,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (2^a) (by decide : (4:ℤ)*64 ≠ 0))
  rw [eq,pow_mul (2:ℤ) 4,←mul_assoc,←mul_pow]
  norm_num

end
end DiatomicSeed

theorem stern_diatomic_filtered_six_dilation (a k : ℕ) :
    ∃ z : ℤ, ¬ 2 ∣ z ∧
      (LUMoment.hankel (fun j => (DiatomicBinary.half j : ℤ)) (2^(a+5+4*k)) (2^a*6)).det =
        2^(4*2^a)*z := by
  rw [Nat.add_assoc a 5,pow_add]
  exact DiatomicSeed.value a k
