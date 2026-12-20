import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# symmetric_det_mod_four_characteristic

Topic: elementary_number_theory   Node: 8d6ae13baeaf

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Reduction of the redoubling congruence to two approximate inverse columns and the characteristic vector.

For any symmetric integer matrix of order n with odd determinant, suppose the pairing of w with each z is congruent modulo two to the quadratic value at z. Then the determinant is congruent modulo four to one plus n minus the quadratic value at w.
-/

namespace FourParity
open Matrix
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800
abbrev R := ZMod 4
abbrev Sq (I : Type) := Matrix I I R
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def rule (A : Sq I) : Prop :=
    A.IsSymm → 2*A.det≠0 →
    ∀ w : I → R, (∀ z, 2*(dotProduct z (A *ᵥ z)-dotProduct w (A *ᵥ z))=0) →
      A.det=1+↑(Fintype.card I)-dotProduct w (A *ᵥ w)

lemma inv (a : R) (ha : 2*a≠0) : IsUnit a := by
  have h : a*a=1 := (show ∀ x : R, 2*x≠0 → x*x=1 by decide +kernel) a ha
  exact ⟨⟨a,a,h,h⟩,rfl⟩

lemma move (A : Sq I) (e : J ≃ I) (h : rule (A.submatrix e e)) : rule A := by
  intro sy ho w hw
  have p : (A.submatrix e e).IsSymm := IsSymm.ext fun i j=>sy.apply _ _
  have f (x y : I → R) :
      dotProduct (x ∘ e) (A.submatrix e e *ᵥ (y ∘ e))=dotProduct x (A *ᵥ y) := by
    rw [submatrix_mulVec_equiv]
    have u : (y ∘ e) ∘ ⇑e.symm = y := by funext i;simp
    rw [u];simp
  rw [←Fintype.card_congr e,← f w w,←det_submatrix_equiv_self e A]
  apply h p (by rwa [det_submatrix_equiv_self])
  intro z
  let y:=z ∘ e.symm
  have g : z=y ∘ e := by funext i;simp [y]
  rw [g,f,f]
  exact hw _

lemma shear (A P Q : Sq I) (e : P*Q=1) (d : P.det=1) (h : rule (Pᵀ*A*P)) :
    rule A := by
  intro sy ho w hw
  have s : (Pᵀ*A*P).IsSymm := by
    unfold IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,sy.eq,Matrix.mul_assoc]
  have det : (Pᵀ*A*P).det=A.det := by rw [det_mul,det_mul,det_transpose,d,mul_one,one_mul]
  have f (x y : I → R) :
      dotProduct x ((Pᵀ*A*P) *ᵥ y) = dotProduct (P *ᵥ x) (A *ᵥ (P *ᵥ y)) := by
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  have E : P *ᵥ (Q *ᵥ w)=w := by rw [mulVec_mulVec,e,one_mulVec]
  have g:=h s (by rwa [det]) (Q *ᵥ w) (fun z=>by rw [f,f,E];exact hw _)
  rwa [det,f,E] at g

lemma diag (A : Sq I) (D : Sq J) (ha : rule A) (hd : rule D) :
    rule (fromBlocks A 0 0 D) := by
  intro sy ho w hw
  have a : A.IsSymm := IsSymm.ext fun i j=>sy.apply (.inl i) (.inl j)
  have b : D.IsSymm := IsSymm.ext fun i j=>sy.apply (.inr i) (.inr j)
  rw [det_fromBlocks_zero₂₁] at ho ⊢
  have aa : 2*A.det≠0:=fun e=>ho (by rw [←mul_assoc,e,zero_mul])
  have dd : 2*D.det≠0:=fun e=>ho (by rw [mul_comm A.det,←mul_assoc,e,zero_mul])
  let x:=w ∘ Sum.inl
  let y:=w ∘ Sum.inr
  have w' : w=Sum.elim x y := by funext i;cases i <;> rfl
  have f (s t : I → R) (u v : J → R) :
      dotProduct (Sum.elim s u) ((fromBlocks A 0 0 D) *ᵥ Sum.elim t v) =
        dotProduct s (A *ᵥ t) + dotProduct u (D *ᵥ v) := by
    rw [fromBlocks_mulVec,sumElim_dotProduct_sumElim]
    simp [Function.comp_def]
  rw [w'] at hw ⊢
  have h₁:=ha a aa x fun z=>by
    have t:=hw (Sum.elim z 0)
    rw [f,f] at t
    simpa using t
  have h₂:=hd b dd y fun z=>by
    have t:=hw (Sum.elim 0 z)
    rw [f,f] at t
    simpa using t
  have m : A.det*D.det=A.det+D.det-1 :=
    (show ∀ x y : R,2*x≠0 → 2*y≠0 → x*y=x+y-1 by decide +kernel) _ _ aa dd
  rw [m,h₁,h₂,f,Fintype.card_sum,Nat.cast_add]
  ring

lemma remove (A : Sq I) (B : Matrix I J R) (D : Sq J)
    (a : rule A) (h : 2*A.det≠0) (ih : ∀ W : Sq J,rule W) (s : A.IsSymm) :
    rule (fromBlocks A B Bᵀ D) := by
  let U:=A⁻¹*B
  let P : Sq (I ⊕ J):=fromBlocks 1 (-U) 0 1
  let Q : Sq (I ⊕ J):=fromBlocks 1 U 0 1
  have t : A*U=B := mul_nonsing_inv_cancel_left _ _ (inv _ h)
  have t' : Uᵀ*A=Bᵀ := by rw [←s.eq,←transpose_mul,t]
  have e : P*Q=1 := by simp [P,Q,fromBlocks_multiply,fromBlocks_one]
  have d : P.det=1 := by simp [P,det_fromBlocks_zero₂₁]
  apply shear _ P Q e d
  rw [Matrix.mul_assoc]
  have E : (fromBlocks A B Bᵀ D)*P=fromBlocks A 0 Bᵀ (-(Bᵀ*U)+D) := by
    simp [P,fromBlocks_multiply,t]
  rw [E]
  unfold P
  rw [fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_one,transpose_neg,transpose_zero,Matrix.one_mul,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,Matrix.neg_mul,t',neg_add_cancel]
  exact diag _ _ a (ih _)

lemma reduce (C : Sq (I ⊕ J)) (a : rule (C.submatrix Sum.inl Sum.inl))
    (h : 2*(C.submatrix Sum.inl Sum.inl).det≠0) (ih : ∀ W : Sq J,rule W) :
    rule C := by
  intro sy
  let A:=C.submatrix Sum.inl Sum.inl
  let B:=C.submatrix Sum.inl Sum.inr
  let D:=C.submatrix Sum.inr Sum.inr
  have t : A.IsSymm:=IsSymm.ext fun i j=>sy.apply (.inl i) (.inl j)
  have e : C=fromBlocks A B Bᵀ D := by
    ext (i|i) (j|j) <;> first | rfl | exact sy.apply _ _
  rw [e] at sy ⊢
  exact remove A B D a h ih t sy

lemma singleton (A : Sq (Fin 1)) : rule A := by
  intro _ h w hw
  have t:=hw (fun _=>1)
  simp [dotProduct,mulVec,det_fin_one] at h t ⊢
  exact (show ∀ a x : R,2*a≠0 → 2*(a-x*a)=0 → a=1+1-x*(a*x) by decide +kernel) _ _ h t

lemma pair (A : Sq (Fin 2)) (a : 2*A 0 0=0) (c : 2*A 1 1=0)
    (b : 2*A 0 1≠0) (s : A.IsSymm) : 2*A.det≠0 ∧ rule A := by
  have e : A 1 0=A 0 1:=s.apply _ _
  have d : A.det=3 := by
    rw [det_fin_two,e]
    exact (show ∀ a b c : R, 2*a=0 → 2*c=0 → 2*b≠0 → a*c-b*b=3 by decide +kernel) _ _ _ a c b
  refine ⟨by rw [d];decide,?_⟩
  intro _ _ w hw
  have t:=hw ![1,0]
  have u:=hw ![0,1]
  rw [d,Fintype.card_fin]
  simp [dotProduct,mulVec,Fin.sum_univ_two,e] at t u ⊢
  have x : 2*w 0=0 := by
    have r : 2*w 0*A 0 1=0 := by linear_combination -u+(1-w 1)*c
    exact (inv _ b).mul_right_cancel (by rw [r,zero_mul])
  have y : 2*w 1=0 := by
    have r : 2*w 1*A 0 1=0 := by linear_combination -t+(1-w 0)*a
    exact (inv _ b).mul_right_cancel (by rw [r,zero_mul])
  have m : ∀ x y : R, 2*x=0 → 2*y=0 → x*y=0 := by decide +kernel
  have r:=m _ _ x x
  have q:=m _ _ x y
  have p:=m _ _ y y
  have h : (3:R)=1+2 := by decide
  linear_combination h+A 0 0*r+2*A 0 1*q+A 1 1*p

lemma pick (n : ℕ) (A : Sq (Fin (n+1))) (h : 2*A.det≠0) :
    ∃ j, 2*A 0 j≠0 := by
  by_contra! t
  have v:=congrArg (fun B : Sq (Fin (n+1)) => 2*B 0 0) (mul_adjugate A)
  simp only [mul_apply,Finset.mul_sum,← mul_assoc,t,zero_mul,Finset.sum_const_zero,Matrix.smul_apply,
    smul_eq_mul,one_apply_eq,mul_one] at v
  exact h v.symm

lemma moveTwo (n : ℕ) (j : Fin (n+2)) (h : j≠0) :
    ∃ e : Fin 2 ⊕ Fin n ≃ Fin (n+2), e (.inl 0)=0 ∧ e (.inl 1)=j := by
  let a : Fin 2 ⊕ Fin n ≃ Fin (n+2) := Fintype.equivOfCardEq (by simp [add_comm])
  let b:=a.trans (Equiv.swap (a (.inl 0)) 0)
  have z : b (.inl 0)=0:=by simp [b]
  have m : b (.inl 1)≠0:=by rw [←z];exact b.injective.ne (by simp)
  refine ⟨b.trans (Equiv.swap (b (.inl 1)) j),?_,by simp⟩
  rw [Equiv.trans_apply,z]
  exact Equiv.swap_apply_of_ne_of_ne m.symm h.symm

lemma all (n : ℕ) : ∀ A : Sq (Fin n),rule A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A
    cases n with
    | zero =>
      intro _ _ w _
      simp [dotProduct]
    | succ n =>
      by_cases h : ∃ i,2*A i i≠0
      · obtain ⟨i,hi⟩:=h
        let e : Fin 1 ⊕ Fin n ≃ Fin (n+1) := Fintype.equivOfCardEq (by simp [add_comm])
        let f:=e.trans (Equiv.swap (e (.inl 0)) i)
        have he : f (.inl 0)=i:=by simp [f]
        apply move A f
        apply reduce _ (singleton _) _ (ih n (by omega))
        rw [det_fin_one]
        simpa only [submatrix_apply,he] using hi
      push Not at h
      intro sy ho
      obtain ⟨j,hj⟩:=pick n A ho
      have hj0 : j≠0 := by intro t;subst j;exact hj (h 0)
      cases n with
      | zero => exact False.elim (hj0 (by apply Fin.ext;omega))
      | succ k =>
        obtain ⟨e,e0,e1⟩:=moveTwo k j hj0
        let B:=(A.submatrix e e).submatrix (Sum.inl : Fin 2 → _) Sum.inl
        have hb : B.IsSymm := IsSymm.ext (fun i j=>sy.apply _ _)
        obtain ⟨hu,hb⟩:=pair B (h _) (h _) (by simpa only [B,submatrix_apply,e0,e1] using hj) hb
        exact move A e (reduce _ hb hu (ih k (by omega))) sy ho

lemma castForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    ((dotProduct x (A *ᵥ y):ℤ):R) = dotProduct (fun i=>(x i:R))
       ((Int.castRingHom R).mapMatrix A *ᵥ (fun i=>(y i:R))) := by
  simp [dotProduct,mulVec]

end
end FourParity

open FourParity

theorem symmetric_det_mod_four_characteristic (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (h : M.IsSymm) (ho : ¬ (2:ℤ) ∣ M.det) (w : Fin n → ℤ)
    (hw : ∀ z : Fin n → ℤ, (2:ℤ) ∣ dotProduct z (M.mulVec z) - dotProduct w (M.mulVec z)) :
    (4:ℤ) ∣ M.det - (1 + (n:ℤ) - dotProduct w (M.mulVec w)) := by
  let A:=(Int.castRingHom R).mapMatrix M
  have s : A.IsSymm:=Matrix.IsSymm.ext fun i j=>by simp [A,h.apply i j]
  have d : A.det=(M.det:R) := by unfold A;rw [←RingHom.map_det];rfl
  have g : 2*A.det≠0 := by
    rw [d,show (2:R)=((2:ℤ):R) by norm_num,←Int.cast_mul]
    intro t
    have u:=(ZMod.intCast_zmod_eq_zero_iff_dvd (2*M.det) 4).mp t
    norm_num at u
    omega
  have r:=FourParity.all n A s g (fun i=>(w i:R)) (by
    intro z
    let y : Fin n → ℤ := fun i=>(z i).val
    have e : z=(fun i=>(y i:R)) := by funext i;simp [y,R]
    rw [e,←castForm,←castForm,←Int.cast_sub]
    obtain ⟨a,ha⟩:=hw y
    rw [ha,Int.cast_mul,Int.cast_ofNat,←mul_assoc,show (2:R)*2=0 by decide,zero_mul])
  rw [d,Fintype.card_fin] at r
  change ((4:ℕ):ℤ) ∣ _
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_one,
    Int.cast_natCast,castForm,r,sub_self]
