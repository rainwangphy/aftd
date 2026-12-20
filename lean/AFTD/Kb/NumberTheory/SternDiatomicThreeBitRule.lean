import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondBit
import AFTD.Kb.NumberTheory.SternDiatomicQuarterSecondTest
import AFTD.Kb.NumberTheory.SternDiatomicQuarterGapTest
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Bit

/-!
# stern_diatomic_three_bit_rule

Topic: elementary_number_theory   Node: 648549d2623b

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A step toward excluding singularity in the first doubling of the three-term filter.

Let s be the diatomic sequence. Let k,a,j be natural numbers with k+1=2^a(2j+1). If the remainder modulo two of j+floor(j/2)+floor(j/4)+k is zero, two conclusions follow. First, the square matrix of size 8k+6 with rational entries s(i+l+4)+s(i+l+5)+s(i+l+6) has nonzero determinant. Second, for every natural r, the square matrix of size 2^(r+2)(4k+3)+1 with rational entries s(i+l+2^(r+3)) has nonzero determinant. Indices i,l start at zero.
-/

namespace DiatomicDigits
open DiatomicLift DiatomicPair DiatomicOrigin
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def z (i : ℕ) : ℤ := if i%3=0 then 0 else 1
def Z (u : List ℕ) (j : ℕ) := S u fun i => z (i+j)
def N1 (u : List ℕ) (j : ℕ) := S u fun i => s (2*i+j)
lemma singleE (u : List ℕ) (r : ℕ) :
    Y (E u) r=N1 u (r+2)+N1 u (r+3)+N1 u (r+4) := by
  simp only [Y,S_E,N1,←S_add]
  congr 1
  funext i
  rw [show 2*i+2+r=2*i+(r+2) by omega,show 2*i+3+r=2*i+(r+3) by omega,
    show 2*i+4+r=2*i+(r+4) by omega]
lemma singleO (u v : List ℕ) (r : ℕ) :
    Y (O u v) r=N1 u r+N1 v r := by simp only [Y,S_O,N1]

lemma nn0 (u : List ℕ) (j : ℕ) : N1 u (2*j)=Y u j := by
  simp only [N1,Y,←mul_add,even]
lemma nn1 (u : List ℕ) (j : ℕ) : N1 u (2*j+1)=Y u j+Y u (j+1) := by
  simp only [N1,Y,←S_add]
  congr 1
  funext i
  rw [show 2*i+(2*j+1)=2*(i+j)+1 by omega,odd,Nat.add_assoc]
lemma b0' (u : List ℕ) : N1 u 0=Y u 0 := nn0 u 0
lemma b1' (u : List ℕ) : N1 u 1=Y u 0+Y u 1 := nn1 u 0
lemma b2' (u : List ℕ) : N1 u 2=Y u 1 := nn0 u 1
lemma b3' (u : List ℕ) : N1 u 3=Y u 1+Y u 2 := nn1 u 1
lemma b4' (u : List ℕ) : N1 u 4=Y u 2 := nn0 u 2
lemma b5' (u : List ℕ) : N1 u 5=Y u 2+Y u 3 := nn1 u 2
lemma b6' (u : List ℕ) : N1 u 6=Y u 3 := nn0 u 3
lemma b7' (u : List ℕ) : N1 u 7=Y u 3+Y u 4 := nn1 u 3
lemma b8' (u : List ℕ) : N1 u 8=Y u 4 := nn0 u 4

lemma zE (u : List ℕ) (j : ℕ) : Z (E u) j=Z u 0+Z u 1+Z u 2 := by
  simp only [Z,S_E,←S_add]
  congr 1
  funext i
  have t (a : ℕ) : z a+z (a+1)+z (a+2)=2 := by unfold z;split_ifs <;> omega
  rw [Nat.add_zero,t,show 2*i+3+j=2*i+2+j+1 by omega,
    show 2*i+4+j=2*i+2+j+2 by omega,t]

lemma zO (u v : List ℕ) (r j : ℕ) (hr : (2*r+2*j)%3=0) :
    Z (O u v) r=Z u j+Z v j := by
  have e (i : ℕ) : z (2*i+r)=z (i+j) := by unfold z;split_ifs <;> omega
  simp only [Z,S_O,e]
lemma zO0 (u v : List ℕ) : Z (O u v) 0=Z u 0+Z v 0 := zO u v 0 0 rfl
lemma zO1 (u v : List ℕ) : Z (O u v) 1=Z u 2+Z v 2 := zO u v 1 2 (by decide)
lemma zO2 (u v : List ℕ) : Z (O u v) 2=Z u 1+Z v 1 := zO u v 2 1 (by decide)

lemma fromDvd {x y : ℤ} (h : (16:ℤ) ∣ y) (e : (16:ℤ) ∣ x-y) : (16:ℤ) ∣ x := by omega

def R0 (u v : List ℕ) (a b c w : ℤ) := 2*M u u 0 + 4*M u u 3 + 4*M u u 4 + 4*M u v 0 + 4*M u v 1 + 8*M u v 3 + 4*M u v 4 + 2*M v v 0 + 4*M v v 1 + 12*M v v 2 + 4*M v v 3 + 2*M v v 5 + 6*M v v 6 + 14*M v v 7 + 8*Y v 1 + 8*Y v 3 + 8*Y v 4 + 8*Z u 1 + 8*Z v 1 + 4
def R1 (u v : List ℕ) (a b c w : ℤ) := 2*M u u 1 + 14*M u u 3 + 14*M u u 4 + 4*M u v 1 + 12*M u v 3 + 12*M u v 4 + 2*M v v 1 + 12*M v v 2 + 10*M v v 3 + 8*M v v 5 + 6*M v v 6 + 8*M v v 7 + 6*M v v 8 + 8*Y v 1 + 8*Y v 3 + 8*Y v 4 + 8*Z u 0 + 8*Z u 1 + 8*Z v 0 + 8*Z v 1 + 8*a + 8*b + 4
def R2 (u v : List ℕ) (a b c w : ℤ) := M u u 2 + M u u 3 + M u u 4 + 8*M u v 3 + M v v 2 + 5*M v v 3 + 7*M v v 6 + 4*M v v 7 + 3*M v v 8 + 8*Y v 1 + 8*Y v 3 + 8*Y v 4 + 8*Z u 0 + 8*Z v 0 + 8*b + 8*c + 8*w + 8
def R3 (u v : List ℕ) (a b c w : ℤ) := 4*M u u 3 + 8*M u v 3 + 4*M v v 3 + 8*Z u 0 + 8*Z u 1 + 8*Z v 0 + 8*Z v 1
def R4 (u v : List ℕ) (a b c w : ℤ) := 4*M u u 4 + 4*M u u 8 + 8*M v v 6 + 4*M v v 7 + 4*M v v 8 + 8*Y v 1 + 8*Z u 0 + 8*Z v 0 + 8
def R5 (u v : List ℕ) (a b c w : ℤ) := 4*M u u 5 + 12*M u u 8 + 12*M v v 3 + 4*M v v 6 + 8*Y v 1 + 8*Z u 0 + 8*Z v 0 + 8
def R6 (u v : List ℕ) (a b c w : ℤ) := 4*M u u 6 + 8*M u v 3 + 4*M v v 3 + 8*M v v 6 + 8*M v v 7 + 8*M v v 8 + 8*Y v 1 + 8*Z u 0 + 8*Z u 2 + 8*Z v 0 + 8*Z v 2 + 8*a + 8
def R7 (u v : List ℕ) (a b c w : ℤ) := 4*M u u 7 + 4*M u u 8 + 4*M v v 3 + 4*M v v 6 + 4*M v v 7 + 4*M v v 8 + 8*Y v 1 + 8*Z u 0 + 8*Z u 1 + 8*Z v 0 + 8*Z v 1 + 8*a
def R8 (u v : List ℕ) (a b c w : ℤ) := 8*M u u 8 + 8*M u v 3 + 12*M v v 3 + 8*M v v 5 + 12*M v v 6 + 8*Z u 0 + 8*Z u 1 + 8*Z u 2 + 8*Z v 0 + 8*Z v 1 + 8*Z v 2 + 8
def R9 (u v : List ℕ) (a b c w : ℤ) := 8*M u v 1 + 8*M u v 4 + 8*M v v 1 + 12*M v v 3 + 4*M v v 7 + 12*M v v 8 + 8*Y v 1 + 8*Z u 2 + 8*Z v 2 + 8
def R10 (u v : List ℕ) (a b c w : ℤ) := 2*M u v 2 + 2*M u v 3 + 2*M u v 4 + 14*M v v 5 + 14*M v v 6 + 14*M v v 7 + 8*Y v 3 + 8*Y v 4 + 8*Z u 0 + 8*Z u 2 + 8*Z v 0 + 8*Z v 2 + 8*a
def R11 (u v : List ℕ) (a b c w : ℤ) := 8*M u v 3 + 8*M v v 7 + 8*M v v 8 + 8*Y v 1 + 8*Z u 1 + 8*Z u 2 + 8*Z v 1 + 8*Z v 2 + 8*a + 8
def R12 (u v : List ℕ) (a b c w : ℤ) := 2*M v v 2 + 2*M v v 3 + 14*M v v 5 + 12*M v v 6 + 14*M v v 7 + 14*M v v 8
def R13 (u v : List ℕ) (a b c w : ℤ) := 4*M v v 3 + 8*M v v 6 + 12*M v v 7 + 12*M v v 8 + 8*Z u 0 + 8*Z v 0 + 8*a + 8
def R14 (u v : List ℕ) (a b c w : ℤ) := M v v 4 + 2*M v v 5 + 3*M v v 6 + 2*M v v 7 + M v v 8 + 8*w + 12
def R15 (u v : List ℕ) (a b c w : ℤ) := 4*M v v 5 + 12*M v v 8 + 8*Z u 0 + 8*Z v 0 + 8*a + 8
def R16 (u v : List ℕ) (a b c w : ℤ) := 4*M v v 6 + 4*M v v 7 + 4*M v v 8 + 8*Z u 0 + 8*Z v 0 + 8*a + 8
def R17 (u v : List ℕ) (a b c w : ℤ) := 4*Y u 0 + 4*Y v 0 + 12*Y v 1 + 8*Y v 3 + 4*Y v 4 + 8*Z u 0 + 12*Z u 1 + 4*Z u 2 + 8*Z v 0 + 12*Z v 1 + 4*Z v 2
def R18 (u v : List ℕ) (a b c w : ℤ) := 4*Y u 1 + 4*Y v 1 + 8*Y v 3 + 8*Y v 4 + 4*Z u 0 + 12*Z u 2 + 4*Z v 0 + 12*Z v 2 + 8
def R19 (u v : List ℕ) (a b c w : ℤ) := 4*Y u 2 + 12*Y v 3 + 12*Y v 4 + 4*Z u 0 + 12*Z u 1 + 8*Z u 2 + 4*Z v 0 + 12*Z v 1 + 8*Z v 2 + 8*a + 8
def R20 (u v : List ℕ) (a b c w : ℤ) := 4*Y u 3 + 4*Y v 3 + 4*Z u 1 + 4*Z u 2 + 4*Z v 1 + 4*Z v 2
def R21 (u v : List ℕ) (a b c w : ℤ) := 4*Y u 4 + 8*Y v 3 + 4*Y v 4 + 4*Z u 0 + 8*Z u 1 + 12*Z u 2 + 4*Z v 0 + 8*Z v 1 + 12*Z v 2 + 8*a + 8
def R22 (u v : List ℕ) (a b c w : ℤ) := 8*Y v 1 + 8*a + 8
def R23 (u v : List ℕ) (a b c w : ℤ) := 2*Y v 2 + 2*Y v 3 + 2*Y v 4 + 4*Z u 1 + 4*Z u 2 + 4*Z v 1 + 4*Z v 2
def R24 (u v : List ℕ) (a b c w : ℤ) := 8*Y v 3
def R25 (u v : List ℕ) (a b c w : ℤ) := 8*Y v 4 + 8*a + 8
def R26 (u v : List ℕ) (a b c w : ℤ) := 8*Z u 0 + 8*Z v 1 + 8*Z v 2
def R27 (u v : List ℕ) (a b c w : ℤ) := 8*Z u 1 + 8*Z v 1 + 8
def R28 (u v : List ℕ) (a b c w : ℤ) := 8*Z u 2 + 8*Z v 2 + 8
def R29 (u v : List ℕ) (a b c w : ℤ) := 8*Z v 0 + 8*Z v 1 + 8*Z v 2
structure Stable (u v : List ℕ) (a b c w : ℤ) : Prop where
  r0 : (16:ℤ) ∣ R0 u v a b c w
  r1 : (16:ℤ) ∣ R1 u v a b c w
  r2 : (16:ℤ) ∣ R2 u v a b c w
  r3 : (16:ℤ) ∣ R3 u v a b c w
  r4 : (16:ℤ) ∣ R4 u v a b c w
  r5 : (16:ℤ) ∣ R5 u v a b c w
  r6 : (16:ℤ) ∣ R6 u v a b c w
  r7 : (16:ℤ) ∣ R7 u v a b c w
  r8 : (16:ℤ) ∣ R8 u v a b c w
  r9 : (16:ℤ) ∣ R9 u v a b c w
  r10 : (16:ℤ) ∣ R10 u v a b c w
  r11 : (16:ℤ) ∣ R11 u v a b c w
  r12 : (16:ℤ) ∣ R12 u v a b c w
  r13 : (16:ℤ) ∣ R13 u v a b c w
  r14 : (16:ℤ) ∣ R14 u v a b c w
  r15 : (16:ℤ) ∣ R15 u v a b c w
  r16 : (16:ℤ) ∣ R16 u v a b c w
  r17 : (16:ℤ) ∣ R17 u v a b c w
  r18 : (16:ℤ) ∣ R18 u v a b c w
  r19 : (16:ℤ) ∣ R19 u v a b c w
  r20 : (16:ℤ) ∣ R20 u v a b c w
  r21 : (16:ℤ) ∣ R21 u v a b c w
  r22 : (16:ℤ) ∣ R22 u v a b c w
  r23 : (16:ℤ) ∣ R23 u v a b c w
  r24 : (16:ℤ) ∣ R24 u v a b c w
  r25 : (16:ℤ) ∣ R25 u v a b c w
  r26 : (16:ℤ) ∣ R26 u v a b c w
  r27 : (16:ℤ) ∣ R27 u v a b c w
  r28 : (16:ℤ) ∣ R28 u v a b c w
  r29 : (16:ℤ) ∣ R29 u v a b c w

variable {u v : List ℕ} {a b c w : ℤ}

lemma ev0 (h : Stable u v a b c w) : (16:ℤ) ∣ R0 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r0 (3:ℤ)) (dvd_mul_of_dvd_right h.r2 (8:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r3 (2:ℤ)) h.r4)) (dvd_add (dvd_add h.r5 h.r9) (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) (dvd_mul_of_dvd_right h.r12 (5:ℤ))))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (2:ℤ)) (dvd_mul_of_dvd_right h.r14 (14:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r16 (3:ℤ)) (dvd_mul_of_dvd_right h.r17 (2:ℤ)))) (dvd_add (dvd_add h.r22 h.r24) (dvd_add h.r27 h.r29))))
  clear h
  simp only [R0,R2,R3,R4,R5,R9,R10,R12,R13,R14,R16,R17,R22,R24,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev1 (h : Stable u v a b c w) : (16:ℤ) ∣ R1 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r0 (dvd_mul_of_dvd_right h.r1 (6:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r2 (12:ℤ)) (dvd_mul_of_dvd_right h.r3 (3:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r4 (2:ℤ)) (dvd_mul_of_dvd_right h.r5 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r6 (2:ℤ)) h.r9))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r10 (6:ℤ)) h.r11) (dvd_add h.r12 (dvd_mul_of_dvd_right h.r14 (14:ℤ)))) (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) h.r24)))
  clear h
  simp only [R0,R1,R2,R3,R4,R5,R6,R9,R10,R11,R12,R14,R17,R24,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev2 (h : Stable u v a b c w) : (16:ℤ) ∣ R2 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (3:ℤ)) (dvd_mul_of_dvd_right h.r2 (13:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r4 (2:ℤ)) h.r6)) (dvd_add (dvd_add h.r8 h.r10) (dvd_add (dvd_mul_of_dvd_right h.r12 (2:ℤ)) (dvd_mul_of_dvd_right h.r13 (2:ℤ))))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r14 (7:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ))) (dvd_add h.r16 (dvd_mul_of_dvd_right h.r17 (2:ℤ)))) (dvd_add (dvd_add h.r24 h.r28) h.r29)))
  clear h
  simp only [R1,R2,R4,R6,R8,R10,R12,R13,R14,R15,R16,R17,R24,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev3 (h : Stable u v a b c w) : (16:ℤ) ∣ R3 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r2 (12:ℤ))) (dvd_add h.r3 (dvd_mul_of_dvd_right h.r4 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r5 (2:ℤ)) h.r6) (dvd_add h.r22 h.r26))) (dvd_add h.r27 h.r29))
  clear h
  simp only [R1,R2,R3,R4,R5,R6,R22,R26,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev4 (h : Stable u v a b c w) : (16:ℤ) ∣ R4 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r3 (3:ℤ)) h.r4) (dvd_add (dvd_mul_of_dvd_right h.r5 (3:ℤ)) (dvd_mul_of_dvd_right h.r6 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r7 (3:ℤ)) h.r8) (dvd_add h.r11 (dvd_mul_of_dvd_right h.r13 (3:ℤ))))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r14 (8:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ))) (dvd_add h.r16 (dvd_mul_of_dvd_right h.r17 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (2:ℤ)) h.r22) (dvd_add h.r25 h.r28)))) h.r29)
  clear h
  simp only [R3,R4,R5,R6,R7,R8,R11,R13,R14,R15,R16,R17,R18,R22,R25,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev5 (h : Stable u v a b c w) : (16:ℤ) ∣ R5 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (6:ℤ)) (dvd_mul_of_dvd_right h.r2 (12:ℤ))) (dvd_add h.r3 h.r4)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r5 (2:ℤ)) (dvd_mul_of_dvd_right h.r6 (3:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r7 (2:ℤ)) (dvd_mul_of_dvd_right h.r10 (4:ℤ))))) (dvd_add (dvd_add (dvd_add h.r11 (dvd_mul_of_dvd_right h.r12 (4:ℤ))) (dvd_add h.r13 (dvd_mul_of_dvd_right h.r16 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ))) (dvd_add h.r25 h.r26)))) h.r28)
  clear h
  simp only [R1,R2,R3,R4,R5,R6,R7,R10,R11,R12,R13,R16,R17,R18,R25,R26,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev6 (h : Stable u v a b c w) : (16:ℤ) ∣ R6 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r2 (12:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r5 (3:ℤ)) (dvd_mul_of_dvd_right h.r6 (3:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r7 (3:ℤ)) h.r11) (dvd_add h.r13 (dvd_mul_of_dvd_right h.r16 (2:ℤ))))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ))) (dvd_add h.r22 h.r25)))
  clear h
  simp only [R1,R2,R5,R6,R7,R11,R13,R16,R17,R18,R22,R25,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev7 (h : Stable u v a b c w) : (16:ℤ) ∣ R7 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r2 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r3 (2:ℤ)) (dvd_mul_of_dvd_right h.r4 (2:ℤ)))) (dvd_add (dvd_add h.r5 h.r6) (dvd_add h.r7 h.r8))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) (dvd_mul_of_dvd_right h.r12 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r14 (8:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r16 (3:ℤ)) (dvd_mul_of_dvd_right h.r17 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r18 (2:ℤ)) h.r25)))) (dvd_add (dvd_add h.r26 h.r27) (dvd_add h.r28 h.r29)))
  clear h
  simp only [R1,R2,R3,R4,R5,R6,R7,R8,R10,R12,R14,R15,R16,R17,R18,R25,R26,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev8 (h : Stable u v a b c w) : (16:ℤ) ∣ R8 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (6:ℤ)) (dvd_mul_of_dvd_right h.r2 (12:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r3 (3:ℤ)) (dvd_mul_of_dvd_right h.r4 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r6 (2:ℤ)) (dvd_mul_of_dvd_right h.r7 (2:ℤ))) (dvd_add h.r8 h.r11))) (dvd_add (dvd_add (dvd_add h.r13 (dvd_mul_of_dvd_right h.r15 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r16 (3:ℤ)) h.r22)) (dvd_add h.r27 h.r29)))
  clear h
  simp only [R1,R2,R3,R4,R6,R7,R8,R11,R13,R15,R16,R22,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev9 (h : Stable u v a b c w) : (16:ℤ) ∣ R9 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r0 (4:ℤ)) (dvd_mul_of_dvd_right h.r1 (6:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r2 (4:ℤ)) h.r3)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r4 (2:ℤ)) h.r8) (dvd_add h.r9 h.r11))) (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (2:ℤ)) (dvd_mul_of_dvd_right h.r16 (3:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ)))) (dvd_add (dvd_add h.r22 h.r25) h.r26)))
  clear h
  simp only [R0,R1,R2,R3,R4,R8,R9,R11,R13,R16,R17,R18,R22,R25,R26,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev10 (h : Stable u v a b c w) : (16:ℤ) ∣ R10 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (4:ℤ)) h.r3) (dvd_add h.r10 h.r11)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r12 (5:ℤ)) (dvd_mul_of_dvd_right h.r13 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r14 (14:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ))))) (dvd_add (dvd_add (dvd_add h.r22 h.r24) (dvd_add h.r25 h.r27)) h.r28))
  clear h
  simp only [R2,R3,R10,R11,R12,R13,R14,R18,R22,R24,R25,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev11 (h : Stable u v a b c w) : (16:ℤ) ∣ R11 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (8:ℤ)) (dvd_mul_of_dvd_right h.r3 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) (dvd_mul_of_dvd_right h.r12 (4:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ))) (dvd_add h.r22 h.r25))) (dvd_add (dvd_add h.r26 h.r28) h.r29))
  clear h
  simp only [R2,R3,R10,R11,R12,R17,R18,R22,R25,R26,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev12 (h : Stable u v a b c w) : (16:ℤ) ∣ R12 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r3 (3:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r12 (4:ℤ)) (dvd_mul_of_dvd_right h.r14 (12:ℤ)))) (dvd_add (dvd_add h.r26 h.r27) h.r29))
  clear h
  simp only [R1,R3,R12,R14,R26,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev13 (h : Stable u v a b c w) : (16:ℤ) ∣ R13 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r2 (4:ℤ))) (dvd_add h.r3 (dvd_mul_of_dvd_right h.r4 (2:ℤ)))) (dvd_add (dvd_add h.r8 (dvd_mul_of_dvd_right h.r10 (4:ℤ))) (dvd_add h.r11 (dvd_mul_of_dvd_right h.r12 (4:ℤ))))) (dvd_add (dvd_add (dvd_add h.r13 (dvd_mul_of_dvd_right h.r14 (8:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) h.r16)) (dvd_add (dvd_add h.r22 h.r28) h.r29)))
  clear h
  simp only [R1,R2,R3,R4,R8,R10,R11,R12,R13,R14,R15,R16,R22,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev14 (h : Stable u v a b c w) : (16:ℤ) ∣ R14 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (3:ℤ)) h.r3) (dvd_add (dvd_mul_of_dvd_right h.r10 (3:ℤ)) h.r11)) (dvd_add h.r13 (dvd_mul_of_dvd_right h.r14 (3:ℤ))))
  clear h
  simp only [R2,R3,R10,R11,R13,R14,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev15 (h : Stable u v a b c w) : (16:ℤ) ∣ R15 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (4:ℤ)) (dvd_mul_of_dvd_right h.r4 (2:ℤ))) (dvd_add h.r8 (dvd_mul_of_dvd_right h.r10 (4:ℤ)))) (dvd_add (dvd_add h.r11 h.r13) (dvd_add (dvd_mul_of_dvd_right h.r14 (12:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ))))) (dvd_add (dvd_add (dvd_add h.r16 h.r22) (dvd_add h.r26 h.r27)) h.r28))
  clear h
  simp only [R2,R4,R8,R10,R11,R13,R14,R15,R16,R22,R26,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev16 (h : Stable u v a b c w) : (16:ℤ) ∣ R16 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r3 (2:ℤ)) (dvd_mul_of_dvd_right h.r4 (2:ℤ))) (dvd_add h.r8 h.r11)) (dvd_add (dvd_add h.r13 (dvd_mul_of_dvd_right h.r14 (8:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) h.r16))) (dvd_add (dvd_add h.r22 h.r26) (dvd_add h.r27 h.r28)))
  clear h
  simp only [R3,R4,R8,R11,R13,R14,R15,R16,R22,R26,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev17 (h : Stable u v a b c w) : (16:ℤ) ∣ R17 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (3:ℤ)) h.r19) (dvd_add h.r22 (dvd_mul_of_dvd_right h.r23 (6:ℤ)))) (dvd_add h.r27 h.r29))
  clear h
  simp only [R17,R18,R19,R22,R23,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev18 (h : Stable u v a b c w) : (16:ℤ) ∣ R18 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r17 (dvd_mul_of_dvd_right h.r19 (3:ℤ))) (dvd_add h.r20 h.r25)) h.r27)
  clear h
  simp only [R17,R18,R19,R20,R25,R27,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev19 (h : Stable u v a b c w) : (16:ℤ) ∣ R19 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (3:ℤ)) (dvd_mul_of_dvd_right h.r20 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r24)) (dvd_add (dvd_add h.r27 h.r28) h.r29))
  clear h
  simp only [R18,R19,R20,R23,R24,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev20 (h : Stable u v a b c w) : (16:ℤ) ∣ R20 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r18 (dvd_mul_of_dvd_right h.r19 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r20 (3:ℤ)) h.r21)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r23 (2:ℤ)) h.r24) (dvd_add h.r25 h.r26))) h.r27)
  clear h
  simp only [R18,R19,R20,R21,R23,R24,R25,R26,R27,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev21 (h : Stable u v a b c w) : (16:ℤ) ∣ R21 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (2:ℤ)) (dvd_mul_of_dvd_right h.r19 (3:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r20 (2:ℤ)) (dvd_mul_of_dvd_right h.r21 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r23 (6:ℤ)) h.r24) (dvd_add h.r25 h.r28))) h.r29)
  clear h
  simp only [R18,R19,R20,R21,R23,R24,R25,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev22 (h : Stable u v a b c w) : (16:ℤ) ∣ R22 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) (dvd_mul_of_dvd_right h.r18 (2:ℤ))) (dvd_add h.r22 h.r25)) (dvd_add (dvd_add h.r26 h.r27) h.r29))
  clear h
  simp only [R17,R18,R22,R25,R26,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev23 (h : Stable u v a b c w) : (16:ℤ) ∣ R23 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r18 h.r19) (dvd_add (dvd_mul_of_dvd_right h.r23 (2:ℤ)) h.r24)) (dvd_add (dvd_add h.r25 h.r27) h.r29))
  clear h
  simp only [R18,R19,R23,R24,R25,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev24 (h : Stable u v a b c w) : (16:ℤ) ∣ R24 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (2:ℤ)) (dvd_mul_of_dvd_right h.r19 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r27)) h.r28)
  clear h
  simp only [R18,R19,R23,R24,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev25 (h : Stable u v a b c w) : (16:ℤ) ∣ R25 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r19 (2:ℤ)) (dvd_mul_of_dvd_right h.r23 (4:ℤ))) (dvd_add h.r26 h.r27)) h.r29)
  clear h
  simp only [R19,R23,R25,R26,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev26 (h : Stable u v a b c w) : (16:ℤ) ∣ R26 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd h.r26
  clear h
  simp only [R26,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev27 (h : Stable u v a b c w) : (16:ℤ) ∣ R27 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add h.r26 h.r27)
  clear h
  simp only [R26,R27,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev28 (h : Stable u v a b c w) : (16:ℤ) ∣ R28 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add h.r26 h.r28)
  clear h
  simp only [R26,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma ev29 (h : Stable u v a b c w) : (16:ℤ) ∣ R29 (E u) (O u v) 0 a b (a+b+c) := by
  apply fromDvd (dvd_add (dvd_add h.r26 h.r27) (dvd_add h.r28 h.r29))
  clear h
  simp only [R26,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma evS (h : Stable u v a b c w) : Stable (E u) (O u v) 0 a b (a+b+c) :=
  ⟨ev0 h,ev1 h,ev2 h,ev3 h,ev4 h,ev5 h,ev6 h,ev7 h,ev8 h,ev9 h,ev10 h,ev11 h,ev12 h,ev13 h,ev14 h,ev15 h,ev16 h,ev17 h,ev18 h,ev19 h,ev20 h,ev21 h,ev22 h,ev23 h,ev24 h,ev25 h,ev26 h,ev27 h,ev28 h,ev29 h⟩

lemma od0 (h : Stable u v a b c w) : (16:ℤ) ∣ R0 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r0 (dvd_mul_of_dvd_right h.r1 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r2 (8:ℤ)) (dvd_mul_of_dvd_right h.r3 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r4 (2:ℤ)) h.r8) (dvd_add h.r9 (dvd_mul_of_dvd_right h.r10 (6:ℤ))))) (dvd_add (dvd_add (dvd_add h.r12 (dvd_mul_of_dvd_right h.r14 (12:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) h.r16)) (dvd_add (dvd_add h.r22 h.r24) (dvd_add h.r28 h.r29))))
  clear h
  simp only [R0,R1,R2,R3,R4,R8,R9,R10,R12,R14,R15,R16,R22,R24,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od1 (h : Stable u v a b c w) : (16:ℤ) ∣ R1 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r0 (dvd_mul_of_dvd_right h.r2 (12:ℤ))) (dvd_add h.r11 (dvd_mul_of_dvd_right h.r12 (7:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (3:ℤ)) (dvd_mul_of_dvd_right h.r14 (8:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) (dvd_mul_of_dvd_right h.r16 (2:ℤ))))) (dvd_add h.r22 h.r24))
  clear h
  simp only [R0,R1,R2,R11,R12,R13,R14,R15,R16,R22,R24,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od2 (h : Stable u v a b c w) : (16:ℤ) ∣ R2 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r1 (dvd_mul_of_dvd_right h.r2 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r10 (6:ℤ)) (dvd_mul_of_dvd_right h.r12 (6:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r14 (13:ℤ)) h.r24) (dvd_add h.r27 h.r29)))
  clear h
  simp only [R1,R2,R10,R12,R14,R24,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od3 (h : Stable u v a b c w) : (16:ℤ) ∣ R3 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r1 (2:ℤ)) (dvd_mul_of_dvd_right h.r2 (4:ℤ))) (dvd_add h.r13 (dvd_mul_of_dvd_right h.r15 (2:ℤ)))) (dvd_add (dvd_add h.r16 h.r26) (dvd_add h.r28 h.r29)))
  clear h
  simp only [R1,R2,R3,R13,R15,R16,R26,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od4 (h : Stable u v a b c w) : (16:ℤ) ∣ R4 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (4:ℤ)) (dvd_mul_of_dvd_right h.r3 (3:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) (dvd_mul_of_dvd_right h.r14 (4:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r15 (3:ℤ)) (dvd_mul_of_dvd_right h.r16 (3:ℤ))) (dvd_add h.r22 (dvd_mul_of_dvd_right h.r23 (4:ℤ))))) (dvd_add (dvd_add h.r25 h.r27) h.r29))
  clear h
  simp only [R2,R3,R4,R10,R14,R15,R16,R22,R23,R25,R27,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od5 (h : Stable u v a b c w) : (16:ℤ) ∣ R5 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r2 (4:ℤ)) (dvd_mul_of_dvd_right h.r4 (2:ℤ))) (dvd_add h.r8 (dvd_mul_of_dvd_right h.r10 (4:ℤ)))) (dvd_add (dvd_add h.r11 (dvd_mul_of_dvd_right h.r14 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (3:ℤ)) (dvd_mul_of_dvd_right h.r16 (3:ℤ))))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r25) h.r29))
  clear h
  simp only [R2,R4,R5,R8,R10,R11,R14,R15,R16,R23,R25,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od6 (h : Stable u v a b c w) : (16:ℤ) ∣ R6 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r3 (dvd_mul_of_dvd_right h.r10 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r12 (4:ℤ)) h.r13)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r15 (2:ℤ)) h.r16) (dvd_add h.r22 (dvd_mul_of_dvd_right h.r23 (4:ℤ))))) h.r25)
  clear h
  simp only [R3,R6,R10,R12,R13,R15,R16,R22,R23,R25,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od7 (h : Stable u v a b c w) : (16:ℤ) ∣ R7 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r3 (dvd_mul_of_dvd_right h.r4 (2:ℤ))) (dvd_add h.r8 h.r11)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (2:ℤ)) (dvd_mul_of_dvd_right h.r16 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r25))) (dvd_add (dvd_add h.r26 h.r27) (dvd_add h.r28 h.r29)))
  clear h
  simp only [R3,R4,R7,R8,R11,R13,R16,R23,R25,R26,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od8 (h : Stable u v a b c w) : (16:ℤ) ∣ R8 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r4 (2:ℤ)) h.r8) (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) h.r11)) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r12 (4:ℤ)) h.r15) (dvd_add (dvd_mul_of_dvd_right h.r16 (3:ℤ)) h.r22))) (dvd_add (dvd_add h.r27 h.r28) h.r29))
  clear h
  simp only [R4,R8,R10,R11,R12,R15,R16,R22,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od9 (h : Stable u v a b c w) : (16:ℤ) ∣ R9 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r9 (dvd_mul_of_dvd_right h.r10 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r13 (2:ℤ)) (dvd_mul_of_dvd_right h.r14 (8:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r15 (3:ℤ)) (dvd_mul_of_dvd_right h.r16 (2:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r25))) (dvd_add (dvd_add h.r26 h.r27) h.r28))
  clear h
  simp only [R9,R10,R13,R14,R15,R16,R23,R25,R26,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od10 (h : Stable u v a b c w) : (16:ℤ) ∣ R10 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r10 (3:ℤ)) h.r11) (dvd_add (dvd_mul_of_dvd_right h.r12 (3:ℤ)) (dvd_mul_of_dvd_right h.r13 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r14 (4:ℤ)) h.r22) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r24))) h.r25)
  clear h
  simp only [R10,R11,R12,R13,R14,R22,R23,R24,R25,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od11 (h : Stable u v a b c w) : (16:ℤ) ∣ R11 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r10 (4:ℤ)) (dvd_mul_of_dvd_right h.r12 (4:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r14 (8:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r16 (2:ℤ)) h.r22) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r25))) (dvd_add h.r27 h.r28))
  clear h
  simp only [R10,R11,R12,R14,R15,R16,R22,R23,R25,R27,R28,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od12 (h : Stable u v a b c w) : (16:ℤ) ∣ R12 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r13 (2:ℤ)) (dvd_mul_of_dvd_right h.r14 (8:ℤ))) (dvd_mul_of_dvd_right h.r15 (2:ℤ)))
  clear h
  simp only [R12,R13,R14,R15,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od13 (h : Stable u v a b c w) : (16:ℤ) ∣ R13 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r13 (dvd_mul_of_dvd_right h.r14 (8:ℤ))) (dvd_add (dvd_mul_of_dvd_right h.r15 (3:ℤ)) (dvd_mul_of_dvd_right h.r16 (2:ℤ)))) h.r26)
  clear h
  simp only [R13,R14,R15,R16,R26,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od14 (h : Stable u v a b c w) : (16:ℤ) ∣ R14 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r14 (5:ℤ)) h.r15) h.r16)
  clear h
  simp only [R14,R15,R16,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od15 (h : Stable u v a b c w) : (16:ℤ) ∣ R15 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_mul_of_dvd_right h.r14 (4:ℤ)) h.r26)
  clear h
  simp only [R14,R15,R26,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od16 (h : Stable u v a b c w) : (16:ℤ) ∣ R16 (O u v) (E v) 1 a b w := by
  apply fromDvd h.r26
  clear h
  simp only [R16,R26,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od17 (h : Stable u v a b c w) : (16:ℤ) ∣ R17 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r17 h.r22) (dvd_add (dvd_mul_of_dvd_right h.r23 (2:ℤ)) h.r25)) h.r29)
  clear h
  simp only [R17,R22,R23,R25,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od18 (h : Stable u v a b c w) : (16:ℤ) ∣ R18 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r17 h.r18) (dvd_add h.r22 (dvd_mul_of_dvd_right h.r23 (2:ℤ)))) (dvd_add (dvd_add h.r24 h.r25) (dvd_add h.r26 h.r27))) (dvd_add h.r28 h.r29))
  clear h
  simp only [R17,R18,R22,R23,R24,R25,R26,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od19 (h : Stable u v a b c w) : (16:ℤ) ∣ R19 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r18 (dvd_mul_of_dvd_right h.r23 (6:ℤ))) (dvd_add h.r24 h.r28)) h.r29)
  clear h
  simp only [R18,R19,R23,R24,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od20 (h : Stable u v a b c w) : (16:ℤ) ∣ R20 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r18 h.r19) (dvd_add (dvd_mul_of_dvd_right h.r23 (4:ℤ)) h.r25)) (dvd_add h.r26 h.r27))
  clear h
  simp only [R18,R19,R20,R23,R25,R26,R27,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od21 (h : Stable u v a b c w) : (16:ℤ) ∣ R21 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r19 (dvd_mul_of_dvd_right h.r23 (6:ℤ))) (dvd_add h.r24 h.r25)) (dvd_add (dvd_add h.r27 h.r28) h.r29))
  clear h
  simp only [R19,R21,R23,R24,R25,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od22 (h : Stable u v a b c w) : (16:ℤ) ∣ R22 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add h.r22 (dvd_mul_of_dvd_right h.r23 (4:ℤ))) h.r25)
  clear h
  simp only [R22,R23,R25,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od23 (h : Stable u v a b c w) : (16:ℤ) ∣ R23 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r23 (3:ℤ)) h.r24) (dvd_add h.r27 h.r28)) h.r29)
  clear h
  simp only [R23,R24,R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od24 (h : Stable u v a b c w) : (16:ℤ) ∣ R24 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_mul_of_dvd_right h.r23 (4:ℤ))
  clear h
  simp only [R23,R24,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od25 (h : Stable u v a b c w) : (16:ℤ) ∣ R25 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_zero (16:ℤ))
  clear h
  simp only [R25,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od26 (h : Stable u v a b c w) : (16:ℤ) ∣ R26 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add h.r26 h.r29)
  clear h
  simp only [R26,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od27 (h : Stable u v a b c w) : (16:ℤ) ∣ R27 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add h.r28 h.r29)
  clear h
  simp only [R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od28 (h : Stable u v a b c w) : (16:ℤ) ∣ R28 (O u v) (E v) 1 a b w := by
  apply fromDvd (dvd_add h.r27 h.r29)
  clear h
  simp only [R27,R28,R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma od29 (h : Stable u v a b c w) : (16:ℤ) ∣ R29 (O u v) (E v) 1 a b w := by
  apply fromDvd h.r29
  clear h
  simp only [R29,ee,oo,eo,oe,singleE,singleO,zE,zO0,zO1,zO2,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,b0',b1',b2',b3',b4',b5',b6',b7',b8']
  omega

lemma odS (h : Stable u v a b c w) : Stable (O u v) (E v) 1 a b w :=
  ⟨od0 h,od1 h,od2 h,od3 h,od4 h,od5 h,od6 h,od7 h,od8 h,od9 h,od10 h,od11 h,od12 h,od13 h,od14 h,od15 h,od16 h,od17 h,od18 h,od19 h,od20 h,od21 h,od22 h,od23 h,od24 h,od25 h,od26 h,od27 h,od28 h,od29 h⟩

lemma out0 (h : Stable u v a b c w) : (16:ℤ) ∣ (4*(M v v 2+2*M v v 3+3*M v v 4+2*M v v 5+M v v 6)) := by
  apply fromDvd (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r12 (2:ℤ)) h.r13) (dvd_add (dvd_mul_of_dvd_right h.r14 (12:ℤ)) h.r15))
  clear h
  simp only [R12,R13,R14,R15]
  omega

lemma out1 (h : Stable u v a b c w) : (16:ℤ) ∣ (2*((M v v 2+2*M v v 3+3*M v v 4+2*M v v 5+M v v 6)+(M v v 3+2*M v v 4+3*M v v 5+2*M v v 6+M v v 7)-4)) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add h.r12 h.r13) (dvd_add (dvd_mul_of_dvd_right h.r14 (10:ℤ)) (dvd_mul_of_dvd_right h.r15 (2:ℤ)))) h.r16)
  clear h
  simp only [R12,R13,R14,R15,R16]
  omega

lemma out2 (h : Stable u v a b c w) : (16:ℤ) ∣ (4*((2*(Y u 0+Y v 0)+(Y u 1+Y v 1)-(Z u 2+Z v 2)-(Z u 0+Z v 0))-2*a)) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r17 (2:ℤ)) h.r18) (dvd_add h.r22 h.r24)) (dvd_add (dvd_add h.r26 h.r27) (dvd_add h.r28 h.r29)))
  clear h
  simp only [R17,R18,R22,R24,R26,R27,R28,R29]
  omega

lemma out3 (h : Stable u v a b c w) : (16:ℤ) ∣ (4*((2*(Y u 1+Y v 1)+(Y u 2+Y v 2)-(Z u 0+Z v 0)-(Z u 1+Z v 1))-2+2*a)) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r18 (2:ℤ)) h.r19) (dvd_add (dvd_mul_of_dvd_right h.r23 (2:ℤ)) h.r27)) h.r28)
  clear h
  simp only [R18,R19,R23,R27,R28]
  omega

lemma out4 (h : Stable u v a b c w) : (16:ℤ) ∣ (2*((M u v 2+M v v 2-Y v 2)+(M u v 3+M v v 3-Y v 3)+(M u v 4+M v v 4-Y v 4)-2*(Y u 3+Y v 3)+2*(2*(Y u 2+Y v 2)+(Y u 3+Y v 3)-(Z u 1+Z v 1)-(Z u 2+Z v 2)))) := by
  apply fromDvd (dvd_add (dvd_add (dvd_add (dvd_add h.r10 h.r12) (dvd_add (dvd_mul_of_dvd_right h.r14 (2:ℤ)) (dvd_mul_of_dvd_right h.r19 (2:ℤ)))) (dvd_add (dvd_add (dvd_mul_of_dvd_right h.r23 (3:ℤ)) h.r24) (dvd_add h.r25 h.r27))) h.r28)
  clear h
  simp only [R10,R12,R14,R19,R23,R24,R25,R27,R28]
  omega

lemma out5 (h : Stable u v a b c w) : (16:ℤ) ∣ ((M v v 4+2*M v v 5+3*M v v 6+2*M v v 7+M v v 8)+12-8*w) := by
  apply fromDvd h.r14
  clear h
  simp only [R14]
  omega

lemma base : Stable [] [0] 0 0 0 0 := by
  constructor <;> decide +kernel

open DiatomicPhase

lemma squareZ (i : ℕ) : (4:ℤ) ∣ s i^2-z i := by
  have e:=sqPer (mod3 i)
  have h : s (i%3)^2=z i := by
    unfold z
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with a|a|a <;> simp [a,b0,b1,s2]
  rwa [h] at e

lemma alphaZ (u v : List ℕ) (i j : ℕ) (h : (i+2)%3=j%3) :
    (4:ℤ) ∣ alpha (u++v) i -
      (2*(Y u i+Y v i)+(Y u (i+1)+Y v (i+1))-(Z u j+Z v j)-(Z u i+Z v i)) := by
  simp only [Y,Z,alpha,← S_app,← S_mul,← S_add,← S_sub]
  apply modZero
  intro l
  have h₁ : z (l+i+2)=z (l+j) := by unfold z;split_ifs <;> omega
  have h₂ : z (l+i+3)=z (l+i) := by unfold z;split_ifs <;> omega
  have e:=squareZ (l+i+2)
  have f:=squareZ (l+i+3)
  rw [h₁] at e
  rw [h₂] at f
  rw [y,←Nat.add_assoc]
  omega

lemma twiceT (v : List ℕ) (i : ℕ) :
    2*T v i=Y v i+Y v (i+1)+Y v (i+2) := by
  simp only [T,Y,← S_add,← S_mul]
  congr 1
  funext l
  simpa only [Nat.add_assoc] using (two (l+i)).symm

lemma twiceL (u v : List ℕ) (i : ℕ) :
    2*S u (fun j=>T v (j+i))=M u v i+M u v (i+1)+M u v (i+2) := by
  simp only [← S_mul,twiceT,DiatomicOrigin.M,L,Y,S_add]
  simp only [Nat.add_left_comm,Nat.add_assoc,Nat.add_comm]

lemma twiceQ (v : List ℕ) (i : ℕ) :
    2*sumQ v i=M v v (2+i)+2*M v v (3+i)+3*M v v (4+i)+2*M v v (5+i)+M v v (6+i) := by
  simp only [sumQ,S_add,Nat.add_assoc,mul_add,twiceL]
  rw [show 2+(i+1)=3+i by omega,show 2+(i+2)=4+i by omega,show 3+(i+1)=4+i by omega,
    show 3+(i+2)=5+i by omega,show 4+(i+1)=5+i by omega,show 4+(i+2)=6+i by omega]
  ring

lemma twiceBeta (u v : List ℕ) :
    2*beta u v = (M u v 2+M v v 2-Y v 2)+(M u v 3+M v v 3-Y v 3)+
      (M u v 4+M v v 4-Y v 4)-2*(Y u 3+Y v 3)+2*alpha (u++v) 2+16 := by
  have y2 : y 2= -6 := by decide +kernel
  unfold beta DiatomicPhase.shift
  simp only [S_sub,S_app,y2,b3,zero_add,mul_sub,mul_add,twiceL,twiceT,Nat.reduceAdd]
  unfold Y
  ring

lemma arith (a q r x y e : ℤ)
    (hq : (2:ℤ) ∣ q) (hr : (4:ℤ) ∣ q+r-2) (hx : (4:ℤ) ∣ x-2*a)
    (hy : (4:ℤ) ∣ y-2+2*a) (he : (4:ℤ) ∣ e) :
    (16:ℤ) ∣ -2*(q+r)+q^2+r^2+2*x*q+2*y*r+4*e-(2*q-2*r+12+8*a) := by
  obtain ⟨i,hi⟩:=hr
  obtain ⟨j,hj⟩:=hx
  obtain ⟨l,hl⟩:=hy
  obtain ⟨p,hp⟩:=he
  rw [show r=4*i+2-q by omega,show x=4*j+2*a by omega,show y=4*l+2-2*a by omega,hp]
  rcases (show q=4*(q/4) ∨ q=4*(q/4)+2 by omega) with h|h <;>
    conv_rhs => rw [h];ring_nf
  all_goals omega

lemma result (h : Stable u v a b c w) :
    (16:ℤ) ∣ DiatomicQuarter.residue v+bit u v-8*(w+a) := by
  have e0:=out0 h
  have e1:=out1 h
  have e2:=out2 h
  have e3:=out3 h
  have e4:=out4 h
  have e5:=out5 h
  have q:=twiceQ v 0
  have r:=twiceQ v 1
  simp only [Nat.reduceAdd] at q r
  have x:=alphaZ u v 0 2 rfl
  have y':=alphaZ u v 1 0 rfl
  have z':=alphaZ u v 2 1 rfl
  have e:=twiceBeta u v
  simp only [Nat.reduceAdd] at x y' z'
  have t : (16:ℤ) ∣ bit u v-(2*sumQ v 0-2*sumQ v 1+12+8*a) :=
    arith _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold DiatomicQuarter.residue
  omega

def phase (k : ℕ) : ℤ :=
  if k%2=0 then ↑(k/2%2)+↑(k/4%2)+↑(k/8%2) else phase (k/2)
termination_by k
decreasing_by omega

lemma evenPhase (k : ℕ) : phase (2*k)=(↑(k%2):ℤ)+↑(k/2%2)+↑(k/4%2) := by
  rw [phase,if_pos (by omega)]
  omega
lemma oddPhase (k : ℕ) : phase (2*k+1)=phase k := by
  rw [phase,if_neg (by omega),show (2*k+1)/2=k by omega]

lemma attain (k : ℕ) :
    ∃ u v, Pair k u v ∧ Stable u v (k%2 : ℕ) (k/2%2 : ℕ) (k/4%2 : ℕ) (phase k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k=0
    · subst k
      rw [phase,if_pos rfl]
      exact ⟨[],[0],DiatomicPair.start,by simpa using base⟩
    obtain ⟨u,v,p,t⟩:=ih (k/2) (by omega)
    generalize hk : k/2=l at p t
    obtain hl|hl : k=2*l ∨ k=2*l+1 := by omega
    · subst k
      rw [evenPhase,show 2*l%2=0 by omega,show 2*l/4=l/2 by omega]
      exact ⟨_,_,p.evenPair,evS t⟩
    subst k
    rw [oddPhase,show (2*l+1)%2=1 by omega,show (2*l+1)/4=l/2 by omega]
    exact ⟨_,_,p.oddPair,odS t⟩

lemma regular (k : ℕ) (h : (2:ℤ) ∣ phase k+↑(k%2)) :
    (LUMoment.hankel DiatomicBlocks.t 4 (8*k+6)).det≠0 := by
  obtain ⟨u,v,p,t⟩:=attain k
  have e:=result t
  have r:=DiatomicQuarter.always p
  by_cases q : (16:ℤ) ∣ DiatomicQuarter.residue v
  · exact stern_diatomic_quarter_gap_test k u v p q
  have hb:=stern_diatomic_quarter_second_bit k u v p (by omega)
  have eq : LUMoment.hankel DiatomicBlocks.t 4 (8*k+6) =
      Matrix.of (fun i j : Fin (8*k+6) =>
        (sternDiatomic (i.val+j.val+4) : ℚ) + sternDiatomic (i.val+j.val+5) +
          sternDiatomic (i.val+j.val+6)) := by
    ext i j
    simp [LUMoment.hankel,DiatomicBlocks.t,DiatomicBlocks.s,Nat.add_assoc]
  rwa [eq]

lemma trailing (a k j : ℕ) (e : k+1=2^a*(2*j+1)) :
    phase k=(↑(j%2):ℤ)+↑(j/2%2)+↑(j/4%2) := by
  induction a generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at e
    rw [show k=2*j by omega,evenPhase]
  | succ a ih =>
    rw [pow_succ',mul_assoc] at e
    rw [show k=2*(k/2)+1 by omega,oddPhase]
    exact ih _ (by omega)

end
end DiatomicDigits

theorem stern_diatomic_three_bit_rule (k a j : ℕ) (e : k+1=2^a*(2*j+1))
    (h : (j+j/2+j/4+k)%2=0) :
    (Matrix.of (fun i l : Fin (8*k+6) =>
      (sternDiatomic (i.val+l.val+4) : ℚ) + sternDiatomic (i.val+l.val+5) +
        sternDiatomic (i.val+l.val+6))).det ≠ 0 ∧
    ∀ r : ℕ, (Matrix.of (fun i l : Fin (2^(r+2)*(4*k+3)+1) =>
      (sternDiatomic (i.val+l.val+2^(r+3)) : ℚ))).det ≠ 0 := by
  have t:=DiatomicDigits.regular k (by rw [DiatomicDigits.trailing a k j e];omega)
  refine ⟨t,?_⟩
  intro r hz
  have d:=(stern_diatomic_half_grid_equivalence r (4*k+3)).mp hz
  rw [show 4*(4*k+3)+1=2*(8*k+6)+1 by omega,show 8=2*4 by rfl] at d
  rcases (DiatomicBlocks.odd_iff 4 (8*k+6)).mp d with g|g
  · obtain ⟨i,hi,_⟩:=(stern_diatomic_fourth_shift_vanishing_iff _).mp g
    omega
  exact t g
