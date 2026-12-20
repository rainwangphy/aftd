import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGapCenters
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.M

/-!
# stern_diatomic_filtered_border_discriminant

Topic: elementary_number_theory   Node: 824cf78d3929

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Projection for the even orders of the three-term filter after doubling the shift.

Let b be half the sum of three consecutive terms of the diatomic sequence. Write B(h,n) for its order-n Hankel matrix at shift h. Fix any natural h,n,d. For integral coefficient vectors p,w of length n+1 assume p and w+xp both annihilate the first n rows of the moment functional at shift h modulo d. Let Q be the two by two Gram matrix of the interleaved pairs (p,0) and (w−p,p) under B(2h,2n+2), even coordinates first in each pair. Then p[n]^4 times det B(2h,2n+2) is congruent to (−1)^n times det B(h,n) squared times det Q modulo d. For d=0 the hypotheses and conclusion mean exact equality.
-/

namespace DiatomicCompression
open Matrix LUMoment DiatomicRep DiatomicBase
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3300
set_option linter.unusedSimpArgs false

abbrev First (n : ℕ) := Fin (n+1) ⊕ Fin (n+1)
abbrev SortIdx (n : ℕ) := Fin n ⊕ Fin 2 ⊕ Fin n
abbrev Plane (n : ℕ) := Z n × Z n
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
variable {n : ℕ}

def order (n : ℕ) : SortIdx n ≃ First n where
  toFun := Sum.elim (fun i => Sum.inl i.castSucc)
    (Sum.elim (fun j => if j=0 then Sum.inl (Fin.last n) else Sum.inr (Fin.last n))
      (fun i => Sum.inr i.castSucc))
  invFun := Sum.elim (Fin.lastCases (.inr (.inl 0)) (fun i => .inl i))
    (Fin.lastCases (.inr (.inl 1)) (fun i => .inr (.inr i)))
  left_inv := by
    rintro (i|j|i)
    · simp
    · fin_cases j <;> simp
    · simp
  right_inv := by
    rintro (i|i) <;> refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

section Scalar
variable {R : Type} [CommRing R]
def swap (n : ℕ) (R : Type) [CommRing R] : Matrix (SortIdx n) (SortIdx n) R :=
  let j : Matrix (Fin n) (Fin 2 ⊕ Fin n) R := fromCols 0 1
  let p := fromRows (1 : Sq n R) (-jᵀ)
  1 - p*pᵀ

lemma swapDet (n : ℕ) : (swap n R).det = (-1:R)^n := by
  let j : Matrix (Fin n) (Fin 2 ⊕ Fin n) R := fromCols 0 1
  let p := fromRows (1 : Sq n R) (-jᵀ)
  have e : (1 : Sq n R)-pᵀ*p= -1 := by
    simp [p,j,transpose_fromRows,transpose_fromCols,fromCols_mul_fromRows]
  change (1-p*pᵀ).det = _
  rw [det_one_sub_mul_comm,e,Matrix.det_neg,det_one,Fintype.card_fin,mul_one]

lemma swapRow (G : Matrix (SortIdx n) (SortIdx n) R) (k : SortIdx n) :
    (∀ i, (swap n R*G) (.inl i) k=G (.inr (.inr i)) k) ∧
    (∀ i, (swap n R*G) (.inr (.inl i)) k=G (.inr (.inl i)) k) ∧
    (∀ i, (swap n R*G) (.inr (.inr i)) k=G (.inl i) k) := by
  simp only [swap,Matrix.sub_mul,one_mul,Matrix.mul_assoc]
  simp [Matrix.mul_apply,Fintype.sum_sum_type,fromRows_apply_inl,fromRows_apply_inr,fromCols_apply_inl,fromCols_apply_inr,
    Matrix.one_apply,ite_mul,Finset.sum_neg_distrib]

lemma corner (G : Matrix (SortIdx n) (SortIdx n) R)
    (K : Sq n R) (D : Sq 2 R)
    (a : ∀ i j, G (.inr (.inr i)) (.inl j)=K i j)
    (b : ∀ i j, G (.inl i) (.inr (.inr j))=K i j)
    (c : ∀ i j, G (.inr (.inr i)) (.inr (.inr j))=0)
    (d : ∀ i j, G (.inr (.inr i)) (.inr (.inl j))=0)
    (e : ∀ i j, G (.inr (.inl i)) (.inr (.inr j))=0)
    (f : ∀ i j, G (.inr (.inl i)) (.inr (.inl j))=D i j) :
    G.det = (-1:R)^n * K.det^2 * D.det := by
  let E : Matrix (Fin 2 ⊕ Fin n) (Fin n) R := (swap n R*G).submatrix Sum.inr Sum.inl
  let L : Matrix (Fin n) (Fin 2) R := G.submatrix Sum.inl (fun i=>.inr (.inl i))
  have h : swap n R*G=fromBlocks K 0 E (fromBlocks D 0 L K) := by
    ext i j
    rcases i with i|i|i
    · rw [(swapRow _ _).1]
      rcases j with j|j|j <;> simp [a,c,d]
    · rcases j with j|j|j
      · rfl
      · rw [(swapRow _ _).2.1,f];rfl
      · rw [(swapRow _ _).2.1,e];rfl
    · rcases j with j|j|j
      · rfl
      · rw [(swapRow _ _).2.2];rfl
      · rw [(swapRow _ _).2.2,b];rfl
  have t:=congrArg Matrix.det h
  rw [det_mul,swapDet,det_fromBlocks_zero₁₂,det_fromBlocks_zero₁₂] at t
  calc
    G.det = ((-1:R)^n*(-1)^n)*G.det := by rw [←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    _ = _ := by rw [mul_assoc,t];ring
end Scalar

def pair (h : ℕ) (x y : Plane n) := form (B (2*h)) (zip x.1 x.2) (zip y.1 y.2)
lemma symPair (h : ℕ) (x y : Plane n) : pair h x y=pair h y x := DiatomicRep.symm _ _ _

def rise (y : Z n) : Z (n+1) := Fin.cons 0 y
def both (y : Z n) := pad y + rise y
def iso (y : Z n) : Plane (n+1) := (-both y,pad y)
def unit (i : Fin n) : Z n := fun j => if i=j then 1 else 0

def vectors (p w : Z (n+1)) : Fin 2 → Plane (n+1) := ![(p,0),(w-p,p)]
def small (h : ℕ) (p w : Z (n+1)) : Sq 2 ℤ := Matrix.of fun i j =>
    pair h (vectors p w i) (vectors p w j)

def row (p w : Z (n+1)) : First n → Plane (n+1) :=
  Sum.elim (Fin.lastCases (p,0) (fun i => (pad (unit i),0)))
    (Fin.lastCases (w-p,p) (fun i => iso (unit i)))

def stack (p : Z (n+1)) : Sq (n+1) ℤ := (1 : Sq (n+1) ℤ).updateRow (Fin.last n) p
lemma detStack (p : Z (n+1)) : (stack p).det=p (Fin.last n) := by
  have h:=det_updateRow_sum (1 : Sq (n+1) ℤ) (Fin.last n) p
  have e : (∑ k, p k • (1 : Sq (n+1) ℤ) k)=p := by
    funext i
    simp [Finset.sum_apply,Matrix.one_apply]
  rw [e,det_one,smul_eq_mul,mul_one] at h
  exact h

lemma short (i : Fin n) (j : Fin (n+1)) :
    pad (unit i) j=(1 : Sq (n+1) ℤ) i.castSucc j := by
  refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [pad,unit,Matrix.one_apply]

def table (p w : Z (n+1)) : Matrix (First n) (First n) ℤ :=
  Matrix.of fun i => Sum.elim (row p w i).1 (row p w i).2

lemma detTable (p w : Z (n+1)) : (table p w).det=p (Fin.last n)^2 := by
  let L : Sq (n+1) ℤ := (table p w).submatrix Sum.inr Sum.inl
  have e : table p w=fromBlocks (stack p) 0 L (stack p) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · refine Fin.lastCases ?_ (fun u => ?_) i <;> simp [table,row,stack,short]
    · refine Fin.lastCases ?_ (fun u => ?_) i <;> simp [table,row]
    · rfl
    · refine Fin.lastCases ?_ (fun u => ?_) i <;> simp [table,row,stack,iso,short]
  rw [e,det_fromBlocks_zero₁₂,detStack,sq]

def gram (h : ℕ) (p w : Z (n+1)) : Matrix (First n) (First n) ℤ :=
  Matrix.of fun i j => pair h (row p w i) (row p w j)

lemma gramDet (h : ℕ) (p w : Z (n+1)) :
    (gram h p w).det=p (Fin.last n)^4*(hankel b (2*h) (2*(n+1))).det := by
  let e:=DiatomicBlocks.perm (n+1)
  let M:=hankel b (2*h) (2*(n+1))
  have g (i k : First n) :
      zip (row p w i).1 (row p w i).2 (e k) = table p w i k := by
    simp [zip,e,table]
  have eq : gram h p w=table p w * M.submatrix e e * (table p w)ᵀ := by
    ext i j
    simp only [gram,Matrix.of_apply,pair,form,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm,←e.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [←e.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    simp only [g,Matrix.submatrix_apply,M,hankel,B]
    ring
  rw [eq,det_mul,det_mul,det_transpose,det_submatrix_equiv_self,detTable]
  unfold M
  ring

lemma bothR (g : ℕ → ℤ) (x : Z (n+1)) (v : Z n) :
    form g x (both v) = form g x (pad v)+form (fun i=>g (i+1)) x (pad v) := by
  have e : form g x (rise v) = form (fun i=>g (i+1)) x (pad v) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f:=fun j => g (i.val+j.val+1)*x i*pad v j)]
    simp [rise,pad,Nat.add_assoc]
  rw [←e]
  simp only [form,both,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma bothL (g : ℕ → ℤ) (x : Z (n+1)) (v : Z n) :
    form g (both v) x = form g (pad v) x+form (fun i=>g (i+1)) (pad v) x := by
  rw [DiatomicRep.symm,bothR,DiatomicRep.symm _ x,DiatomicRep.symm _ x]

lemma abc (h : ℕ) (x y : Z n) :
    form (A h) x y + form (A (h+1)) x y + form (A (h+2)) x y = 2*form (B h) x y := by
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  unfold A B
  have e:=DiatomicLift.two (i.val+j.val+h)
  simp only [Nat.add_assoc] at e ⊢
  linear_combination (x i*y j)*e

lemma shear (h : ℕ) (x : Plane (n+1)) (v : Z n) :
    pair h x (iso v) = -form (B h) x.1 (pad v)-form (B h) x.2 (both v) := by
  have neg (g : ℕ → ℤ) (z w : Z (n+1)) : form g z (-w) = -form g z w := by
    simp [form,Finset.sum_neg_distrib]
  have h2 : (fun i => A h (i+1))=A (h+1) := by
    funext i; unfold A; congr 1; omega
  have h3 : (fun i => A (h+1) (i+1))=A (h+2) := by
    funext i; unfold A; congr 1; omega
  rw [pair,(blocks _ _ _ _ _).2.2]
  simp only [iso,neg,bothR,h2,h3]
  linear_combination -abc h x.1 (pad v) - abc h x.2 (pad v)

lemma isotropic (h : ℕ) (u v : Z n) : pair h (iso u) (iso v)=0 := by
  have neg (g : ℕ → ℤ) (z w : Z (n+1)) : form g (-z) w = -form g z w := by
    simp [form,Finset.sum_neg_distrib]
  rw [shear]
  simp only [iso,neg,bothL,bothR]
  ring

lemma firstLast (h : ℕ) (i j : Fin n) :
    pair h (pad (unit i),0) (iso (unit j)) = -b (i.val+j.val+h) := by
  rw [shear]
  simp only [formPad]
  simp [form,unit,B,eq_comm]

def eqns (h d : ℕ) (p w : Z (n+1)) :=
    (∀ i : Fin n, (d:ℤ) ∣ DiatomicSecond.ev b p (i.val+h)) ∧
    (∀ i : Fin n, (d:ℤ) ∣ DiatomicSecond.ev b w (i.val+h)+DiatomicSecond.ev b p (i.val+h+1))

lemma forcing (h d : ℕ) (p w : Z (n+1)) (hd : eqns h d p w)
    (i : Fin 2) (j : Fin n) : (d:ℤ) ∣ pair h (vectors p w i) (iso (unit j)) := by
  have line (f : Z (n+1)) (a : ℕ) :
      form (B a) f (pad (unit j))=DiatomicSecond.ev b f (j.val+a) := by
    unfold B
    rw [formE,Fin.sum_univ_castSucc]
    simp [pad,unit]
  have e : (fun i => B h (i+1))=B (h+1) := by
    funext i;unfold B;congr 1;omega
  have sub (x y z : Z (n+1)) :
      form (B h) (x-y) z=form (B h) x z-form (B h) y z := by
    simp only [form,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have a:=hd.1 j
  have g:=hd.2 j
  rw [shear]
  fin_cases i
  · change (d:ℤ) ∣ -form (B h) p (pad (unit j))-form (B h) 0 (both (unit j))
    rw [line]
    simpa [form] using dvd_neg.mpr a
  · change (d:ℤ) ∣ -form (B h) (w-p) (pad (unit j))-form (B h) p (both (unit j))
    rw [sub,bothR,e,line,line,line,←Nat.add_assoc]
    rw [show ∀ a b c : ℤ,-(a-b)-(b+c)= -(a+c) by intros;ring]
    exact dvd_neg.mpr g

lemma result (h d : ℕ) (p w : Z (n+1)) (hd : eqns h d p w) :
    (d:ℤ) ∣ p (Fin.last n)^4*(hankel b (2*h) (2*(n+1))).det -
      (-1:ℤ)^n*(hankel b h n).det^2*(small h p w).det := by
  let f := Int.castRingHom (ZMod d)
  let G : Matrix (SortIdx n) (SortIdx n) (ZMod d) :=
    (f.mapMatrix (gram h p w)).submatrix (order n) (order n)
  let K : Sq n (ZMod d) := f.mapMatrix (-(hankel b h n))
  let D : Sq 2 (ZMod d) := f.mapMatrix (small h p w)
  have eq (i j : SortIdx n) : G i j=
      (pair h (row p w (order n i)) (row p w (order n j)) : ZMod d) := rfl
  have e (i : Fin 2) : row p w (order n (.inr (.inl i)))=vectors p w i := by
    fin_cases i <;> simp [row,order,vectors]
  have l (i : Fin n) : row p w (order n (.inl i)) = (pad (unit i),0) := by simp [row,order]
  have r (i : Fin n) : row p w (order n (.inr (.inr i))) = iso (unit i) := by simp [row,order]
  have res : G.det = (-1:ZMod d)^n*K.det^2*D.det := by
    apply corner
    · intro i j
      rw [eq,r,l,symPair,firstLast,Nat.add_comm j.val];rfl
    · intro i j
      rw [eq,l,r,firstLast];rfl
    · intro i j
      rw [eq,r,r,isotropic,Int.cast_zero]
    · intro i j
      rw [eq,r,e,symPair,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact forcing _ _ _ _ hd _ _
    · intro i j
      rw [eq,e,r,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact forcing _ _ _ _ hd _ _
    · intro i j
      rw [eq,e,e];rfl
  unfold G K D at res
  rw [det_submatrix_equiv_self,←RingHom.map_det,←RingHom.map_det,←RingHom.map_det,
    gramDet,Matrix.det_neg,Fintype.card_fin,map_mul f ((-1:ℤ)^n),mul_pow, map_pow,←pow_mul,mul_comm n 2,pow_mul] at res
  norm_num [f] at res
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact res
end
end DiatomicCompression

theorem stern_diatomic_filtered_border_discriminant (h n d : ℕ) (p w : Fin (n+1) → ℤ)
    (hp : ∀ i : Fin n, (d:ℤ) ∣ DiatomicSecond.ev DiatomicLift.t p (i.val+h))
    (hw : ∀ i : Fin n, (d:ℤ) ∣ DiatomicSecond.ev DiatomicLift.t w (i.val+h)+
        DiatomicSecond.ev DiatomicLift.t p (i.val+h+1)) :
    (d:ℤ) ∣ p (Fin.last n)^4*(LUMoment.hankel DiatomicLift.t (2*h) (2*(n+1))).det -
      (-1:ℤ)^n*(LUMoment.hankel DiatomicLift.t h n).det^2*
        (DiatomicCompression.small h p w).det := DiatomicCompression.result h d p w ⟨hp,hw⟩
