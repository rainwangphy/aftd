import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_odd_shift_sum

Topic: elementary_number_theory   Node: adeee83bdc15

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1. The paper proves nonvanishing at shift zero from order two on and asks for the zeros at dyadic shifts. This recurrence treats every odd shift, including the shift-one base case of the dyadic reduction.

Write H(r,n) for the determinant over the rationals of the order-n Hankel matrix with entry s(i+j+r) at zero-based indices i,j, for the diatomic sequence s. Let T(r,n) be the corresponding determinant for t(j)=s(j)+s(j+1)+s(j+2). For all natural numbers h, m and d with d ≤ 1 and m+d ≥ 1, we have H(2h+1,2m+d) = H(h+1,m+d) T(h,m) + H(h,m+1) T(h+1,m+d−1), taking the order-zero determinant to be 1.
-/

set_option maxHeartbeats 5200000
set_option maxRecDepth 3450

namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

abbrev Idx (p q : ℕ) := Fin p ⊕ Fin q
abbrev Sq (p q : ℕ) := Matrix (Idx p q) (Idx p q) ℚ
variable {p q : ℕ}
def pushP (A : Sq p q) (f : Fin p → Fin q → ℚ) : Sq p q :=
  Matrix.of fun i => Sum.elim (fun j=>A i (.inl j) + ∑ k, A i (.inr k)* f j k) (fun j=>A i (.inr j))
def pushQ (A : Sq p q) (f : Fin q → Fin p → ℚ) : Sq p q :=
  Matrix.of fun i => Sum.elim (fun j=>A i (.inl j)) (fun j=>A i (.inr j) + ∑ k, A i (.inl k)* f j k)

lemma detP (A : Sq p q) (f : Fin p → Fin q → ℚ) : (pushP A f).det=A.det := by
  have h : pushP A f=A * fromBlocks (1 : Matrix (Fin p) (Fin p) ℚ) 0 (Matrix.of f)ᵀ 1 := by
    ext i j
    cases j <;> simp [pushP,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  rw [h,det_mul,det_fromBlocks_zero₁₂,det_one,det_one,mul_one,mul_one]

lemma detQ (A : Sq p q) (f : Fin q → Fin p → ℚ) : (pushQ A f).det=A.det := by
  have h : pushQ A f=A * fromBlocks (1 : Matrix (Fin p) (Fin p) ℚ) (Matrix.of f)ᵀ 0 1 := by
    ext i j
    cases j <;> simp [pushQ,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,add_comm]
  rw [h,det_mul,det_fromBlocks_zero₂₁,det_one,det_one,mul_one,mul_one]

lemma hits {α : Type} [Fintype α] (f : α→ℚ) (g : α→Prop) [DecidablePred g]
    (a : α) (ha : g a) (u : ∀ b,g b→b=a) :
    (∑ b, f b * (if g b then 1 else 0))=f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · exact fun b _ h=> by simp [mt (u b) h]
  simp

lemma misses {α : Type} [Fintype α] (f : α→ℚ) (g : α→Prop) [DecidablePred g]
    (h : ∀ b, ¬g b) :
    (∑ b,f b * (if g b then 1 else 0))=0 := by simp [h]

lemma block21 (A : Sq p q) (B : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin q) (Fin q) ℚ)
    (a : ∀ i j,A (.inl i) (.inl j)=B i j)
    (b : ∀ i j,A (.inr i) (.inl j)=0)
    (c : ∀ i j,A (.inr i) (.inr j)=C i j) : A.det=B.det*C.det := by
  have h : A=fromBlocks B (A.submatrix Sum.inl Sum.inr) 0 C := by
    ext i j
    cases i <;> cases j <;> simp [a,b,c]
  rw [h,det_fromBlocks_zero₂₁]

lemma block12 (A : Sq p q) (B : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin q) (Fin q) ℚ)
    (a : ∀ i j,A (.inl i) (.inl j)=B i j)
    (b : ∀ i j,A (.inl i) (.inr j)=0)
    (c : ∀ i j,A (.inr i) (.inr j)=C i j) : A.det=B.det*C.det := by
  have h : A=fromBlocks B 0 (A.submatrix Sum.inr Sum.inl) C := by
    ext i j
    cases i <;> cases j <;> simp [a,b,c]
  rw [h,det_fromBlocks_zero₁₂]

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

variable {p q : ℕ}
def matchP (r : ℕ) (j : Fin p) (k : Fin q) : ℚ := if j.val=k.val+r then 1 else 0
def matchQ (r : ℕ) (k : Fin q) (j : Fin p) : ℚ := -matchP r j k
def wing (A : Sq p q) (r : ℕ) := pushP (pushQ (pushP A (matchP r)) (matchQ r)) (matchP r)

lemma detWing (A : Sq p q) (r : ℕ) : (wing A r).det=A.det := by
  rw [wing,detP,detQ,detP]

lemma pHit (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (k : Fin q) (h : j.val=k.val+r) :
    pushP A (matchP r) i (.inl j) = A i (.inl j) + A i (.inr k) := by
  simp only [pushP,Matrix.of_apply,Sum.elim_inl,matchP]
  exact congrArg (_+·) (hits _ _ k h (fun b e=>Fin.ext (by omega)))

lemma qHit (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (k : Fin q) (h : j.val=k.val+r) :
    pushQ A (matchQ r) i (.inr k) = A i (.inr k) - A i (.inl j) := by
  simp only [pushQ,Matrix.of_apply,Sum.elim_inr,matchQ,matchP,mul_neg,Finset.sum_neg_distrib]
  rw [hits _ _ j h (fun b e=>Fin.ext (by omega)),sub_eq_add_neg]

lemma wingP (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (k : Fin q) (h : j.val=k.val+r) :
    wing A r i (.inl j)=A i (.inr k) := by
  rw [wing,pHit _ _ _ _ _ h,qHit _ _ _ _ _ h]
  change pushP A (matchP r) i (.inl j)+(A i (.inr k)-pushP A (matchP r) i (.inl j))=_
  ring

lemma wingQ (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (k : Fin q) (h : j.val=k.val+r) :
    wing A r i (.inr k) = -A i (.inl j) := by
  change pushQ (pushP A (matchP r)) (matchQ r) i (.inr k)=_
  rw [qHit _ _ _ _ _ h,pHit _ _ _ _ _ h]
  change A i (.inr k)-(A i (.inl j)+A i (.inr k))=_
  ring

lemma wingPoff (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (h : ∀ k : Fin q,j.val≠k.val+r) :
    wing A r i (.inl j) = A i (.inl j) := by
  have miss (C : Sq p q) : pushP C (matchP r) i (.inl j)=C i (.inl j) := by
    simp [pushP,matchP,h]
  rw [wing,miss]
  exact miss A

lemma wingQoff (A : Sq p q) (r : ℕ) (i : Idx p q) (k : Fin q) (h : ∀ j : Fin p,j.val≠k.val+r) :
    wing A r i (.inr k) = A i (.inr k) := by
  change pushQ (pushP A (matchP r)) (matchQ r) i (.inr k)=_
  simp [pushQ,matchQ,matchP,h,pushP]

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

variable {p q : ℕ}
def source (h p q : ℕ) : Sq p q :=
  fromBlocks
    (Matrix.of fun i j=>s (i.val+j.val+h)+s (i.val+j.val+h+1))
    (Matrix.of fun i j=>s (i.val+j.val+h+1))
    (Matrix.of fun i j=>s (i.val+j.val+h+1))
    (Matrix.of fun i j=>s (i.val+j.val+h+1)+s (i.val+j.val+h+2))

lemma sourceDet (h p q n : ℕ) (a : p+q=n) (b : q≤p) (c : p≤q+1) :
    (source h p q).det=(hankel s (2*h+1) n).det := by
  let e := DiatomicBlocks.split p q n a b c
  rw [←Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change s (i.val+j.val+h)+s (i.val+j.val+h+1) = s (2*i.val+2*j.val+(2*h+1))
      rw [show 2*i.val+2*j.val+(2*h+1)=2*(i.val+j.val+h)+1 by omega,odd]
    | inr j =>
      change s (i.val+j.val+h+1)=s (2*i.val+(2*j.val+1)+(2*h+1))
      rw [show 2*i.val+(2*j.val+1)+(2*h+1)=2*(i.val+j.val+h+1) by omega,even]
  | inr i =>
    cases j with
    | inl j =>
      change s (i.val+j.val+h+1)=s (2*i.val+1+2*j.val+(2*h+1))
      rw [show 2*i.val+1+2*j.val+(2*h+1)=2*(i.val+j.val+h+1) by omega,even]
    | inr j =>
      change s (i.val+j.val+h+1)+s (i.val+j.val+h+2) = s (2*i.val+1+(2*j.val+1)+(2*h+1))
      rw [show 2*i.val+1+(2*j.val+1)+(2*h+1)=2*(i.val+j.val+h+1)+1 by omega,odd]

def subP (A : Sq p q) (r : ℕ) := pushP A (fun j k=> -(matchP r j k))
def prep (h p q : ℕ) : Sq p q := (pushQ (pushQ (source h p q)ᵀ (matchQ 0)) (matchQ 1))ᵀ
def red (h p q : ℕ) := subP (subP (prep h p q) 0) 1

lemma redDet (h p q n : ℕ) (a : p+q=n) (b : q≤p) (c : p≤q+1) :
    (red h p q).det=(hankel s (2*h+1) n).det := by
  rw [red,subP,detP,subP,detP,prep,det_transpose,detQ,detQ,det_transpose,sourceDet h p q n a b c]

lemma subHit (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (k : Fin q) (h : j.val=k.val+r) :
    subP A r i (.inl j) = A i (.inl j) - A i (.inr k) := by
  simp only [subP,pushP,Matrix.of_apply,Sum.elim_inl,matchP,mul_neg,Finset.sum_neg_distrib]
  rw [hits _ _ k h (fun b e=>Fin.ext (by omega)),sub_eq_add_neg]

lemma subMiss (A : Sq p q) (r : ℕ) (i : Idx p q) (j : Fin p) (h : ∀ k : Fin q,j.val≠k.val+r) :
    subP A r i (.inl j) = A i (.inl j) := by
  simp [subP,pushP,matchP,h]

lemma redP (h : ℕ) (i : Idx p q) (j : Fin p) :
    red h p q i (.inl j)=prep h p q i (.inl j) -
      (if z : j.val < q then prep h p q i (.inr ⟨j.val,z⟩) else 0) -
      (if z : 0 < j.val ∧ j.val≤q then prep h p q i (.inr ⟨j.val-1,by omega⟩) else 0) := by
  rw [red]
  split_ifs with e f f
  · rw [subHit _ _ _ _ (⟨j.val-1,by omega⟩:Fin q) (by simp;omega),
        subHit _ _ _ _ ⟨_,e⟩ rfl];rfl
  · rw [subMiss _ _ _ _ (fun k=>by omega),subHit _ _ _ _ ⟨_,e⟩ rfl,sub_zero]
  · rw [subHit _ _ _ _ (⟨j.val-1,by omega⟩:Fin q) (by simp;omega),
        subMiss _ _ _ _ (fun k=>by omega),sub_zero];rfl
  rw [subMiss _ _ _ _ (fun k=>by omega),subMiss _ _ _ _ (fun k=>by omega),sub_zero,sub_zero]

lemma prepLo (h : ℕ) (i : Fin q) (j : Idx p q) (a : q≤p) :
    prep h p q (.inr i) j=source h p q (.inr i) j-source h p q (.inl ⟨i.val,by omega⟩) j -
      (if e : i.val+1<p then source h p q (.inl ⟨i.val+1,e⟩) j else 0) := by
  rw [prep,transpose_apply]
  split_ifs with e
  · rw [qHit _ _ _ ⟨_,e⟩ _ rfl,qHit _ _ _ ⟨i.val,by omega⟩ _ rfl];rfl
  have b : ∀ t:Fin p, t.val≠i.val+1 := by intro t;omega
  let A := pushQ (source h p q)ᵀ (matchQ 0)
  have skip : pushQ A (matchQ 1) j (.inr i) = A j (.inr i) := by
    simp [pushQ,matchQ,matchP,b]
  rw [skip,sub_zero]
  exact qHit _ _ _ ⟨i.val,by omega⟩ _ rfl

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

variable {p q : ℕ}
lemma upQ (h : ℕ) (i : Fin p) (j : Fin q) :
    red h p q (.inl i) (.inr j)=s (i.val+j.val+h+1) := rfl

lemma upP (h : ℕ) (i j : Fin p) (b : q≤p) (c : p≤q+1) :
    red h p q (.inl i) (.inl j)=
       (if j.val=0 then s (i.val+h) else 0) +
       (if j.val=q then s (i.val+j.val+h+1) else 0) := by
  rw [redP]
  have e (k : Fin q) : prep h p q (.inl i) (.inr k)=s (i.val+k.val+h+1) := rfl
  have f : prep h p q (.inl i) (.inl j)=s (i.val+j.val+h)+s (i.val+j.val+h+1) := rfl
  rw [f]
  by_cases d : j.val=0
  · simp [e,d];split_ifs <;> first | omega | ring
  have z : 0<j.val ∧ j.val≤q := by omega
  rw [dif_pos z,e,show i.val+(j.val-1)+h+1=i.val+j.val+h by omega]
  simp only [e]
  split_ifs <;> first | omega | ring

lemma lowQ (h : ℕ) (i : Fin q) (j : Fin q) (a : q≤p) :
    red h p q (.inr i) (.inr j) =
      if i.val+1<p then 0 else s (i.val+j.val+h+2) := by
  change prep h p q (.inr i) (.inr j)=_
  rw [prepLo h i _ a]
  simp only [source,fromBlocks_apply₂₂,fromBlocks_apply₁₂,Matrix.of_apply]
  split_ifs <;> ring

lemma lowP (h : ℕ) (i : Fin q) (j : Fin p) (a : q≤p) (c : p≤q+1) :
    red h p q (.inr i) (.inl j) =
       -t (i.val+j.val+h) + if i.val+1=p ∧ j.val=0 then s (i.val+h+1) else 0 := by
  rw [redP]
  have e (k : Fin q) : prep h p q (.inr i) (.inr k) =
      if i.val+1<p then 0 else s (i.val+k.val+h+2) := lowQ h i k a
  rw [prepLo h i _ a]
  simp only [source,fromBlocks_apply₂₁,fromBlocks_apply₁₁,Matrix.of_apply,e,t]
  by_cases f : i.val+1<p
  · rw [dif_pos f,if_neg (by omega : ¬(i.val+1=p ∧ j.val=0)),
        show i.val+1+j.val+h=i.val+j.val+h+1 by omega]
    simp [f]; ring
  have hj : j.val<q := by omega
  rw [dif_neg f,if_neg f,dif_pos hj]
  by_cases b : j.val=0
  · rw [if_pos (by omega : i.val+1=p ∧ j.val=0)]
    simp [b]; ring
  rw [dif_pos (by omega : 0<j.val ∧ j.val≤q),
    if_neg (by omega : ¬(i.val+1=p ∧ j.val=0)),if_neg f,
    show i.val+(j.val-1)+h+2=i.val+j.val+h+1 by omega]
  ring

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

def front (h m : ℕ) : Idx (m+1) m → ℚ :=
  Sum.elim (fun i => s (i.val+h)) (fun _ => 0)
def leftMat (h m : ℕ) : Sq (m+1) m :=
  (red h (m+1) m).updateCol (.inl 0) (front h m)
def rightMat (h m : ℕ) : Sq (m+1) m :=
  (red h (m+1) m).updateCol (.inl 0)
    ((fun i => red h (m+1) m i (.inl 0)) - front h m)

lemma leftDet (h m : ℕ) :
    (leftMat h m).det = (hankel s h (m+1)).det*(hankel t (h+1) m).det := by
  rw [←detWing _ 1]
  apply block21
  · intro i j
    cases j using Fin.cases with
    | zero =>
      rw [wingPoff _ _ _ _ (fun k => by simp),leftMat,updateCol_self]
      rfl
    | succ j =>
      rw [wingP _ _ _ _ j rfl,leftMat,updateCol_ne (by simp),upQ]
      change _ = s (i.val+(j.val+1)+h)
      congr 1
      omega
  · intro i j
    cases j using Fin.cases with
    | zero =>
      rw [wingPoff _ _ _ _ (fun k=>by simp),leftMat,updateCol_self]
      rfl
    | succ j =>
      rw [wingP _ _ _ _ j rfl,leftMat,updateCol_ne (by simp),lowQ _ _ _ (by omega),if_pos (by omega)]
  intro i j
  rw [wingQ _ _ _ j.succ _ rfl,leftMat,updateCol_ne (by simp),
      lowP _ _ _ (by omega) (by omega),if_neg (by omega),add_zero,neg_neg]
  change t (i.val+(j.val+1)+h)=t (i.val+j.val+(h+1))
  congr 1
  omega

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

lemma rightTop (h m : ℕ) (i j : Fin (m+1)) :
    rightMat h m (.inl i) (.inl j) = if j.val=m then s (i.val+j.val+h+1) else 0 := by
  rw [rightMat,updateCol_apply]
  by_cases u : j=0
  · subst j
    rw [if_pos rfl,Pi.sub_apply,upP _ _ _ (by omega) (by omega)]
    simp only [front,Sum.elim_inl,Fin.val_zero,↓reduceIte]
    ring
  rw [if_neg (by simpa using u),upP _ _ _ (by omega) (by omega),
    if_neg (show j.val ≠ 0 from fun hj => u (Fin.ext hj)),zero_add]

lemma rightBot (h m : ℕ) (i : Fin m) (j : Fin (m+1)) :
    rightMat h m (.inr i) (.inl j) = -t (i.val+j.val+h) := by
  rw [rightMat,updateCol_apply]
  by_cases u : j=0
  · subst j
    rw [if_pos rfl,Pi.sub_apply,lowP _ _ _ (by omega) (by omega),if_neg (by omega)]
    simp [front]
  rw [if_neg (by simpa using u),lowP _ _ _ (by omega) (by omega),
    if_neg (by omega),add_zero]

lemma rightDet (h m : ℕ) :
    (rightMat h m).det = (hankel s (h+1) (m+1)).det*(hankel t h m).det := by
  rw [←detWing _ 0]
  apply block12
  · intro i j
    change _ = s (i.val+j.val+(h+1))
    cases j using Fin.lastCases with
    | last =>
      rw [wingPoff _ _ _ _ (fun k=>by simp;omega),rightTop,Fin.val_last,if_pos rfl,Nat.add_assoc]
    | cast j =>
      rw [wingP _ _ _ _ j rfl,rightMat,updateCol_ne (by simp),upQ]
      change s (i.val+j.val+h+1)=s (i.val+j.val+(h+1))
      rw [Nat.add_assoc]
  · intro i j
    rw [wingQ _ _ _ j.castSucc _ rfl,rightTop,Fin.val_castSucc,if_neg (by omega),neg_zero]
  intro i j
  rw [wingQ _ _ _ j.castSucc _ rfl,rightBot,neg_neg]
  rfl

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

lemma oddDet (h m : ℕ) : (hankel s (2*h+1) (2*m+1)).det =
    (hankel s (h+1) (m+1)).det * (hankel t h m).det +
    (hankel s h (m+1)).det * (hankel t (h+1) m).det := by
  rw [←redDet h (m+1) m _ (by omega) (by omega) (by omega),
      ←leftDet,←rightDet,add_comm (rightMat h m).det,leftMat,rightMat,←det_updateCol_add,
      add_sub_cancel,updateCol_eq_self]

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

def tailPart (h m : ℕ) : Idx (m+1) (m+1) → ℚ :=
  Sum.elim (fun i => -t (m+i.val+h)) (fun _ => 0)
def pureMat (h m : ℕ) : Sq (m+1) (m+1) :=
  (red h (m+1) (m+1)).updateRow (.inr (Fin.last m)) (tailPart h m)
def restMat (h m : ℕ) : Sq (m+1) (m+1) :=
  (red h (m+1) (m+1)).updateRow (.inr (Fin.last m))
    (red h (m+1) (m+1) (.inr (Fin.last m)) - tailPart h m)

lemma pureDet (h m : ℕ) :
    (pureMat h m).det = (hankel s (h+1) (m+1)).det*(hankel t h (m+1)).det := by
  rw [←detWing _ 0]
  apply block21
  · intro i j
    rw [wingP _ _ _ _ j rfl,pureMat,updateRow_ne (by simp),upQ]
    change s (i.val+j.val+h+1)=s (i.val+j.val+(h+1))
    rw [Nat.add_assoc]
  · intro i j
    rw [wingP _ _ _ _ j rfl,pureMat]
    cases i using Fin.lastCases with
    | last => rw [updateRow_self];rfl
    | cast k => rw [updateRow_ne (by simp),lowQ _ _ _ (by omega),if_pos (by simp)]
  intro i j
  rw [wingQ _ _ _ j _ rfl,pureMat]
  cases i using Fin.lastCases with
  | last =>
    rw [updateRow_self]
    exact neg_neg _
  | cast k =>
    rw [updateRow_ne (by simp),lowP _ _ _ (by omega) (by omega),
      if_neg (by simp;omega),add_zero,neg_neg]
    rfl

def outIndex (m : ℕ) : Fin (m+2) → Idx (m+1) (m+1) :=
  Fin.snoc (fun i => Sum.inl i) (Sum.inr (Fin.last m))

def regroup (m : ℕ) : Idx (m+2) m ≃ Idx (m+1) (m+1) :=
  Equiv.ofBijective (Sum.elim (outIndex m) (fun i => Sum.inr i.castSucc)) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by simp [Idx];omega⟩
    intro j
    cases j with
    | inl j => exact ⟨.inl j.castSucc, by simp [outIndex]⟩
    | inr j =>
      cases j using Fin.lastCases with
      | last => exact ⟨.inl (Fin.last (m+1)), by simp [outIndex]⟩
      | cast k => exact ⟨.inr k,rfl⟩)

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

lemma restP (h m : ℕ) (i : Fin (m+2)) (j : Fin (m+1)) :
    restMat h m (outIndex m i) (.inl j) = if j.val=0 then s (i.val+h) else 0 := by
  cases i using Fin.lastCases with
  | last =>
    simp only [outIndex,Fin.snoc_last,restMat,updateRow_self,Pi.sub_apply,
      tailPart,Sum.elim_inl]
    rw [lowP _ _ _ (by omega) (by omega)]
    simp only [Fin.val_last,true_and, and_iff_right rfl,
      show m+1+h=m+h+1 by omega]
    ring
  | cast i =>
    simp only [outIndex,Fin.snoc_castSucc,restMat]
    rw [updateRow_ne (by simp),upP _ _ _ (by omega) (by omega),
      if_neg (by omega : j.val≠m+1),add_zero]
    rfl

lemma restQ (h m : ℕ) (i : Fin (m+2)) (j : Fin (m+1)) :
    restMat h m (outIndex m i) (.inr j) = s (i.val+j.val+h+1) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [outIndex,Fin.snoc_last,restMat,updateRow_self,Pi.sub_apply,
      tailPart,Sum.elim_inr,sub_zero]
    rw [lowQ _ _ _ (by omega),if_neg (by simp)]
    simp only [Fin.val_last]
    congr 1
    omega
  | cast i =>
    simp only [outIndex,Fin.snoc_castSucc,restMat]
    rw [updateRow_ne (by simp),upQ]
    rfl

lemma restDet (h m : ℕ) :
    (restMat h m).det = (hankel s h (m+2)).det*(hankel t (h+1) m).det := by
  rw [←detWing _ 1,←Matrix.det_submatrix_equiv_self (regroup m)]
  apply block12
  · intro i j
    change wing (restMat h m) 1 (outIndex m i) (outIndex m j)=s (i.val+j.val+h)
    cases j using Fin.lastCases with
    | last =>
      rw [show outIndex m (Fin.last (m+1))=.inr (Fin.last m) by simp [outIndex],
          wingQoff _ _ _ _ (fun k=>by simp;omega),restQ,Fin.val_last,Fin.val_last]
      congr 1
      omega
    | cast j =>
      rw [show outIndex m j.castSucc=.inl j by simp [outIndex]]
      cases j using Fin.cases with
      | zero => rw [wingPoff _ _ _ _ (fun k=>by simp),restP,Fin.val_zero,if_pos rfl];rfl
      | succ j =>
        rw [wingP _ _ _ _ j.castSucc rfl,restQ]
        simp only [Fin.val_castSucc,Fin.val_succ]
        congr 1
        omega
  · intro i j
    change wing (restMat h m) 1 (outIndex m i) (.inr j.castSucc)=0
    rw [wingQ _ _ _ j.succ j.castSucc rfl,restP,if_neg (by simp),neg_zero]
  intro i j
  change wing (restMat h m) 1 (.inr i.castSucc) (.inr j.castSucc)=t (i.val+j.val+(h+1))
  rw [wingQ _ _ _ j.succ j.castSucc rfl,restMat,updateRow_ne (by simp),
    lowP _ _ _ (by omega) (by omega),if_neg (by simp),add_zero,neg_neg]
  simp only [Fin.val_castSucc,Fin.val_succ]
  congr 1
  omega

end
end DiatomicAdd



namespace DiatomicAdd
noncomputable section
open Matrix LUMoment DiatomicBlocks

lemma evenDet (h m : ℕ) : (hankel s (2*h+1) (2*(m+1))).det =
    (hankel s (h+1) (m+1)).det * (hankel t h (m+1)).det +
    (hankel s h (m+2)).det * (hankel t (h+1) m).det := by
  rw [←redDet h (m+1) (m+1) _ (by omega) (by omega) (by omega),
      ←pureDet,←restDet,pureMat,restMat,←det_updateRow_add,
      add_sub_cancel,updateRow_eq_self]

end
end DiatomicAdd

theorem stern_diatomic_odd_shift_sum (h m d : ℕ) (hd : d ≤ 1) (hm : 1 ≤ m+d) :
    let H := fun (r n : ℕ) => (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) r n).det
    let T := fun (r n : ℕ) => (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) +
      sternDiatomic (j+1) + sternDiatomic (j+2)) r n).det
    H (2*h+1) (2*m+d) = H (h+1) (m+d) * T h m + H h (m+1) * T (h+1) (m+d-1) := by
  interval_cases d
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact DiatomicAdd.evenDet h m
  exact DiatomicAdd.oddDet h m
