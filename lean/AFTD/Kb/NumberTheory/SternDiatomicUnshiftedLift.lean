import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_unshifted_lift

Topic: elementary_number_theory   Node: fc0bb88380da

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary specialization of Theorem 1.1 of the same paper, with a proof using the binary lift.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. For each positive k, H(0,4k+1) is nonzero.
-/

namespace DiatomicOrigin
open DiatomicLift DiatomicPair

def M (u v : List ℕ) (r : ℕ) := L (fun i => s (i+r)) u v
def N (u v : List ℕ) (r : ℕ) := L (fun i => s (2*i+r)) u v

lemma flip (u v : List ℕ) (r : ℕ) : N u v r = N v u r := symmetric _ _ _
lemma neven (u v : List ℕ) (r : ℕ) : N u v (2*r)=M u v r := by
  unfold N M L
  simp only [←mul_add,even]
lemma nodd (u v : List ℕ) (r : ℕ) : N u v (2*r+1)=M u v r+M u v (r+1) := by
  have aux (i : ℕ) : s (2*i+(2*r+1))=s (i+r)+s (i+(r+1)) := by
    rw [show 2*i+(2*r+1)=2*(i+r)+1 by omega,odd,Nat.add_assoc]
  simp only [M,N,L,aux,S_add]

lemma ee (u : List ℕ) (r : ℕ) : M (E u) (E u) r =
    N u u (r+4) + 2*N u u (r+5) + 3*N u u (r+6)+2*N u u (r+7)+N u u (r+8) := by
  simp only [M,N,L,S_E,S_add]
  ring_nf
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  ring
lemma oo (u v : List ℕ) (r : ℕ) :
    M (O u v) (O u v) r = N u u r + 2*N u v r + N v v r := by
  have he : M (O u v) (O u v) r = N u u r + N u v r + (N v u r + N v v r) := by
    simp only [M,N,L,S_O,S_add,mul_add]
    ring
  rw [he,flip v u]
  ring
lemma eo (u v : List ℕ) (r : ℕ) : M (E u) (O u v) r =
    N u u (r+2)+N u u (r+3)+N u u (r+4)+N u v (r+2)+N u v (r+3)+N u v (r+4) := by
  simp only [M,N,L,S_E,S_O,S_add]
  ring_nf
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  ring
lemma oe (u v : List ℕ) (r : ℕ) : M (O u v) (E v) r =
    N v v (r+2)+N v v (r+3)+N v v (r+4)+N u v (r+2)+N u v (r+3)+N u v (r+4) := by
  simp only [M,N,L,S_O,S_E,S_add]
  ring_nf
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  ring

lemma cyclic (u : List ℕ) (r : ℕ) :
    (2:ℤ) ∣ M u u r+M u u (r+1)+M u u (r+2) := by
  unfold M L
  simp only [← S_add]
  apply modZero
  intro i
  apply modZero
  intro j
  rw [← Nat.add_assoc (i+j) r 1,← Nat.add_assoc (i+j) r 2,two]
  exact dvd_mul_right _ _

lemma para {u : List ℕ} (h : (2:ℤ) ∣ Y u 0) :
    (2:ℤ) ∣ M u u 0 ∧ (2:ℤ) ∣ M u u 3 ∧ (2:ℤ) ∣ M u u 6 ∧
    (2:ℤ) ∣ M u u 1 + M u u 2 ∧ (2:ℤ) ∣ M u u 2 + M u u 5 ∧
    (2:ℤ) ∣ M u u 4 + M u u 5 ∧ (2:ℤ) ∣ M u u 7 + M u u 8 := by
  have hd : (2:ℤ) ∣ M u u 0-Y u 0 := by
    simpa only [M,Y,Nat.add_zero,even] using diag u (fun i => s (i+0))
  have h0 := cyclic u 0
  have h1 := cyclic u 1
  have h2 := cyclic u 2
  have h3 := cyclic u 3
  have h4 := cyclic u 4
  have h6 := cyclic u 6
  norm_num at h0 h1 h2 h3 h4 h6
  omega

def weight (u : List ℕ) := M u u 4+2*M u u 5+3*M u u 6+2*M u u 7+M u u 8
def p1 (u v : List ℕ) :=
  3*M u u 2+7*M u u 3+3*M u u 4 + 6*M u v 2+6*M u v 3+6*M u v 4 +
  3*M v v 2+7*M v v 3+3*M v v 4
def p2 (u v : List ℕ) :=
  2*M u u 1+4*M u u 2+2*M u u 3+2*M u u 4 +
  4*M u v 1+6*M u v 2+2*M u v 3+2*M u v 4 + 2*M v v 1+2*M v v 2
def p4 (u v : List ℕ) :=
  2*M u u 0+4*M u u 2+4*M u u 3 +
  4*M u v 0+4*M u v 1+2*M u v 2+2*M u v 3+6*M u v 4 + 2*M v v 0+4*M v v 1

lemma n0 (u v : List ℕ) : N u v 0 = M u v 0 := neven _ _ 0
lemma n1 (u v : List ℕ) : N u v 1 = M u v 0 + M u v 1 := nodd _ _ 0
lemma n2 (u v : List ℕ) : N u v 2 = M u v 1 := neven _ _ 1
lemma n3 (u v : List ℕ) : N u v 3 = M u v 1 + M u v 2 := nodd _ _ 1
lemma n4 (u v : List ℕ) : N u v 4 = M u v 2 := neven _ _ 2
lemma n5 (u v : List ℕ) : N u v 5 = M u v 2 + M u v 3 := nodd _ _ 2
lemma n6 (u v : List ℕ) : N u v 6 = M u v 3 := neven _ _ 3
lemma n7 (u v : List ℕ) : N u v 7 = M u v 3 + M u v 4 := nodd _ _ 3
lemma n8 (u v : List ℕ) : N u v 8 = M u v 4 := neven _ _ 4
lemma n9 (u v : List ℕ) : N u v 9 = M u v 4 + M u v 5 := nodd _ _ 4
lemma n10 (u v : List ℕ) : N u v 10 = M u v 5 := neven _ _ 5
lemma n11 (u v : List ℕ) : N u v 11 = M u v 5 + M u v 6 := nodd _ _ 5
lemma n12 (u v : List ℕ) : N u v 12 = M u v 6 := neven _ _ 6
lemma n13 (u v : List ℕ) : N u v 13 = M u v 6 + M u v 7 := nodd _ _ 6
lemma n14 (u v : List ℕ) : N u v 14 = M u v 7 := neven _ _ 7
lemma n15 (u v : List ℕ) : N u v 15 = M u v 7 + M u v 8 := nodd _ _ 7
lemma n16 (u v : List ℕ) : N u v 16 = M u v 8 := neven _ _ 8

lemma step0 (u : List ℕ) : (8:ℤ) ∣ weight (E u) - weight u := by
  have h := cyclic u 5
  have hh := cyclic u 4
  have ht := cyclic u 6
  norm_num at h hh ht
  simp only [weight,ee,Nat.reduceAdd,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  omega

end DiatomicOrigin

namespace DiatomicOrigin
open DiatomicLift DiatomicPair

lemma step1 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ weight (O u v) - p1 u v := by
  have ha := para hu
  have hb := para hv
  simp only [weight,p1,oo,Nat.reduceAdd,n4,n5,n6,n7,n8]
  omega

lemma step2 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p1 (E u) (O u v) - p2 u v := by
  have ha := para hu
  have hb := para hv
  simp only [p1,p2,ee,oo,eo,Nat.reduceAdd,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma step4 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p2 (E u) (O u v) - p4 u v := by
  have ha := para hu
  have hb := para hv
  simp only [p2,p4,ee,oo,eo,Nat.reduceAdd,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma step5 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p2 (O u v) (E u) - p4 u v := by
  have ha := para hu
  have hb := para hv
  have hs (i : ℕ) : M (O u v) (E u) i = M (E u) (O u v) i := symmetric _ _ _
  simp only [p2,p4,hs,ee,oo,eo,Nat.reduceAdd,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma step6 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p4 (E u) (O u v) - p4 u v := by
  have ha := para hu
  have hb := para hv
  simp only [p4,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma o2 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p1 (O u v) (E v) - p2 v u := by
  have ha := para hu
  have hb := para hv
  have swap (i : ℕ) : M v u i = M u v i := symmetric _ _ _
  simp only [p1,p2,oo,ee,oe,swap,Nat.reduceAdd,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma o3 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p2 (O u v) (E v) - p4 u v := by
  have ha := para hu
  have hb := para hv
  simp only [p2,p4,oo,ee,oe,Nat.reduceAdd,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma o4 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p2 (E v) (O u v) - p4 u v := by
  have ha := para hu
  have hb := para hv
  have hs (i : ℕ) : M (E v) (O u v) i = M (O u v) (E v) i := symmetric _ _ _
  simp only [p2,p4,hs,oo,ee,oe,Nat.reduceAdd,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega

lemma o5 {u v : List ℕ} (hu : (2:ℤ) ∣ Y u 0) (hv : (2:ℤ) ∣ Y v 0) :
    (8:ℤ) ∣ p4 (O u v) (E v) - p4 u v := by
  have ha := para hu
  have hb := para hv
  simp only [p4,oo,ee,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12]
  omega


def stable (k : ℕ) (u v : List ℕ) :=
  Pair k u v ∧ (2:ℤ) ∣ Y u 0 ∧ (2:ℤ) ∣ Y v 0 ∧
    (0 < k → weight u % 8 = 4) ∧ weight v % 8 = 4 ∧
    p1 u v % 8 = 4 ∧ p2 u v % 8 = 4 ∧ p2 v u % 8 = 4 ∧ p4 u v % 8 = 4

lemma initial : stable 0 [] [0] := by
  refine ⟨start,?_,?_,fun h => by omega,?_,?_,?_,?_,?_⟩ <;>
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small <;>
    norm_num [Y,weight,p1,p2,p4,M,L,s,e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma descend {k : ℕ} {u v : List ℕ} (h : stable k u v) :
    stable (2*k) (E u) (O u v) ∧ stable (2*k+1) (O u v) (E v) := by
  obtain ⟨hh,a,b,c,d,e,f,g,l⟩ := h
  have ho : (2:ℤ) ∣ Y (O u v) 0 := by simpa only [b0,sub_zero] using Yo hh.2.2 0
  have hw : weight (O u v) % 8 = 4 := by have := step1 a b; omega
  constructor
  · refine ⟨hh.evenPair,Ye _ _,ho,?_,hw,?_,?_,?_,?_⟩
    · intro hk
      have := step0 u
      have hc := c (by omega)
      omega
    · have := step2 a b; omega
    · have := step4 a b; omega
    · have := step5 a b; omega
    · have := step6 a b; omega
  · refine ⟨hh.oddPair,ho,Ye _ _,fun _ => hw,?_,?_,?_,?_,?_⟩
    · have := step0 v; omega
    · have := o2 a b; omega
    · have := o3 a b; omega
    · have := o4 a b; omega
    · have := o5 a b; omega

lemma exists_stable (k : ℕ) : ∃ u v, stable k u v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k=0
    · subst k; exact ⟨_,_,initial⟩
    obtain ⟨u,v,hu⟩ := ih (k/2) (by omega)
    obtain ⟨he,ho⟩ := descend hu
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with hk|hk
    · exact ⟨_,_,hk.symm ▸ he⟩
    · exact ⟨_,_,hk.symm ▸ ho⟩

end DiatomicOrigin

namespace DiatomicOrigin
open DiatomicLift DiatomicPair Matrix LUMoment

lemma displaced (u : List ℕ) (i : ℕ) :
    R 1 u (i+1+1)+R 1 u (i+2+1)+R 1 u (i+3+1) =
    S u (fun j => s (i+j+4)+2*s (i+j+5)+3*s (i+j+6)+2*s (i+j+7)+s (i+j+8)) +
      4*t (i+5) := by
  rw [show i+2+1=i+1+2 by omega,show i+3+1=i+1+3 by omega,expandR,
    show i+1+4=i+5 by omega]
  congr 1
  apply congrArg (S u)
  funext j
  unfold DiatomicPair.J
  ring_nf

lemma origin (k : ℕ) (hk : 1 ≤ k) :
    (hankel (fun j => (sternDiatomic j : ℚ)) 0 (4*k+1)).det ≠ 0 := by
  obtain ⟨u,v,hs⟩ := exists_stable k
  have hu : good k u := hs.1.1
  have hw := hs.2.2.2.1 hk
  let q₁ := q (4*k) 1 u
  let q₀ : Fin (4*k+1) → ℤ := Fin.cons (0:ℤ) q₁
  have evalQ (g : ℕ → ℤ) : ∑ j : Fin (4*k+1), q₀ j * g j.val = val 1 u (fun i => g (i+1)) := by
    rw [Fin.sum_univ_succ]
    simp only [q₀,Fin.cons_zero,zero_mul,zero_add,Fin.cons_succ,Fin.val_succ]
    exact eval hu.1 hk (by omega) (fun i => g (i+1))
  have he (i : ℕ) : r 0 q₀ i = R 1 u i := by
    rw [r,evalQ (fun j => s (i+j+0))]
    simp only [R,Nat.add_zero,Nat.add_assoc]
  have hv : valid 0 q₀ := by
    intro i hi
    rw [he]
    exact checkR hu 0 i (by simpa using (show i ≤ 4*k by omega))
  have hq : quad 0 q₀ = weight u + 4*T u 5 + 2*R 1 u 3 := by
    unfold quad
    simp only [he]
    rw [evalQ (R 1 u),val]
    simp only [mul_one,displaced,S_add,S_mul]
    rfl
  have ht := hu.2.2 5 (by omega) (by omega)
  have h6 : s (5+1)=2 := by
    have hz : 5+1=2*3 := rfl
    rw [hz,even,b3]
  rw [h6] at ht
  have hr : (4:ℤ) ∣ R 1 u 3 := checkR hu 0 3 (by simp; omega)
  apply criterion _ _ (by omega) q₀ hv (by omega)
  right
  have ha := DiatomicBinary.regular 0 k hk 0 (4*k) (by decide) (.inr (by simp))
  exact all_even 0 _ ha

end DiatomicOrigin

theorem stern_diatomic_unshifted_lift (k : ℕ) (hk : 1 ≤ k) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 0 (4*k+1)).det ≠ 0 :=
  DiatomicOrigin.origin k hk
