import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicShiftOneAdjacent
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_shift_one_density

Topic: elementary_number_theory   Node: 76a111c6145e

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjecture 5.1 (OP-3911). Uniform count of the possible singular orders at shift one.

For all natural numbers r and n with n at most 4 times 4 to the power r, the integer eight times the number of indices i with 0 ≤ i < n for which the i by i rational matrix with entries s(a+b+1), indexed from a=b=0, has zero determinant is at most n + 468 times 2 to the power r. Here s is the diatomic sequence and these determinants use shift one.
-/

namespace DiatomicCount
set_option linter.unusedSimpArgs false
open DiatomicPair DiatomicOrigin

def sign (z : ℤ) : ℤ := if z%8=4 then -1 else if z%8=0 then 1 else 0
lemma keep {x y : ℤ} (h : (8:ℤ) ∣ x-y) : sign x = sign y := by
  unfold sign
  rw [show x%8=y%8 by omega]
lemma negate {x y : ℤ} (h : (8:ℤ) ∣ x-y-4) : sign x = -sign y := by
  unfold sign
  split_ifs <;> omega
lemma check {x y : ℤ} (h : (8:ℤ) ∣ y) (z : ℤ) (eq : x = y+8*z) : (8:ℤ) ∣ x := by
  rw [eq]
  exact dvd_add h (dvd_mul_right _ _)


def rel0 (u v : List ℕ) : ℤ := 2*M u u 0 + 4*M u v 0 + 2*M u v 2 + 2*M u v 3 + 2*M u v 4 + 2*M v v 0
def rel1 (u v : List ℕ) : ℤ := 2*M u u 1 + 2*M u u 8 + 2*M u v 2 - 2*M u v 3 + 2*M u v 4 - 2*M v v 1 - 2*M v v 2 + 2*M v v 3 + 2*M v v 6 + 4
def rel2 (u v : List ℕ) : ℤ := M u u 2 + M u u 3 + M u u 6 + 3*M u u 8 + 4*M u v 3 - M v v 2 + M v v 3 + M v v 6 - 3*M v v 8 + 4
def rel3 (u v : List ℕ) : ℤ := 2*M u u 3 + 2*M u v 2 - 2*M u v 3 + 2*M u v 4 + 2*M v v 2 + 2*M v v 3 - 2*M v v 8 + 4
def rel4 (u v : List ℕ) : ℤ := M u u 4 + M u u 6 + M u u 8 + 4
def rel5 (u v : List ℕ) : ℤ := 2*M u u 5 + 2*M u u 8 + 2*M v v 6 + 2*M v v 7 - 2*M v v 8
def rel6 (u v : List ℕ) : ℤ := 2*M u u 6 + 2*M u v 2 - 2*M u v 3 + 2*M u v 4 + 2*M v v 2 + 2*M v v 6 - 2*M v v 8 + 4
def rel7 (u v : List ℕ) : ℤ := 2*M u u 7 + 2*M u u 8 + 2*M u v 2 - 2*M u v 3 + 2*M u v 4 + 2*M v v 2 + 2*M v v 7
def rel8 (u v : List ℕ) : ℤ := 4*M u u 8 + 4*M v v 8 + 4
def rel9 (u v : List ℕ) : ℤ := 4*M u v 1 + 4*M u v 4 + 4*M v v 1 + 4*M v v 2 + 4*M v v 7 + 4*M v v 8
def rel10 (u v : List ℕ) : ℤ := 4*M u v 2 + 4*M u v 3 + 4*M u v 4 + 4*M v v 2 + 4*M v v 8
def rel11 (u v : List ℕ) : ℤ := 4*M v v 3 + 4*M v v 7 + 4*M v v 8
def rel12 (u v : List ℕ) : ℤ := M v v 4 + M v v 6 + M v v 8 + 4
def rel13 (u v : List ℕ) : ℤ := 2*M v v 5 + 2*M v v 6 + 2*M v v 7
def rel14 (u v : List ℕ) : ℤ := 4*M v v 6 + 4*M v v 7 + 4*M v v 8
structure Valid (u v : List ℕ) : Prop where
  h0 : (8:ℤ) ∣ rel0 u v
  h1 : (8:ℤ) ∣ rel1 u v
  h2 : (8:ℤ) ∣ rel2 u v
  h3 : (8:ℤ) ∣ rel3 u v
  h4 : (8:ℤ) ∣ rel4 u v
  h5 : (8:ℤ) ∣ rel5 u v
  h6 : (8:ℤ) ∣ rel6 u v
  h7 : (8:ℤ) ∣ rel7 u v
  h8 : (8:ℤ) ∣ rel8 u v
  h9 : (8:ℤ) ∣ rel9 u v
  h10 : (8:ℤ) ∣ rel10 u v
  h11 : (8:ℤ) ∣ rel11 u v
  h12 : (8:ℤ) ∣ rel12 u v
  h13 : (8:ℤ) ∣ rel13 u v
  h14 : (8:ℤ) ∣ rel14 u v

def read0 (u v : List ℕ) : ℤ := M u u 3 + 2*M u u 4 + 3*M u u 5 + 2*M u u 6 + M u u 7
def read1 (u v : List ℕ) : ℤ := M u u 1 - 2*M u u 2 - 2*M u u 3 + M u u 4 + 2*M u v 1 + 4*M u v 2 + 4*M u v 3 + 2*M u v 4 + M v v 1 - 2*M v v 2 - 2*M v v 3 + M v v 4
def read2 (u v : List ℕ) : ℤ := M u u 0 - M u u 1 + 2*M u u 2 - M u u 4 - 2*M u u 5 + M u u 6 + 2*M u v 0 + 4*M u v 1 + 2*M u v 3 + M v v 0 - 3*M v v 1 - M v v 2
def read3 (u v : List ℕ) : ℤ := M u u 0 - 3*M u u 1 - M u u 2 + 2*M u v 0 + 4*M u v 1 + 2*M u v 3 + M v v 0 - M v v 1 + 2*M v v 2 - M v v 4 - 2*M v v 5 + M v v 6
def read4 (u v : List ℕ) : ℤ := - 2*M u u 0 + 4*M u u 1 + 4*M u u 2 + M u u 3 - 3*M u u 5 + M u u 7 + 4*M u v 0 + 2*M u v 2 + 2*M u v 3 + 2*M u v 4 - 2*M v v 0 + 4*M v v 1
def read5 (u v : List ℕ) : ℤ := M u u 1 - 3*M u u 2 - M u u 3 + 2*M u v 1 + 4*M u v 2 + 2*M u v 4 + M v v 1 - M v v 2 + 3*M v v 3 + 4*M v v 4 + 2*M v v 5
def read6 (u v : List ℕ) : ℤ := - 2*M u u 0 + 4*M u u 1 + 4*M u v 0 + 2*M u v 2 + 2*M u v 3 + 2*M u v 4 - 2*M v v 0 + 4*M v v 1 + 4*M v v 2 + M v v 3 - 3*M v v 5 + M v v 7
def read7 (u v : List ℕ) : ℤ := 2*M u u 0 + 4*M u u 1 + 4*M u v 0 - 2*M u v 2 - 2*M u v 3 - 2*M u v 4 + 2*M v v 0 + 4*M v v 1 + 4*M v v 2 - 3*M v v 3 - M v v 4 - 3*M v v 5 - 3*M v v 6 + 3*M v v 7 + M v v 8

lemma left0 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel0 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h4 (4:ℤ))) h.h10) h.h11) h.h14) (M u u 1 + 2*M u u 2 + 3*M u u 3 + M u u 4 - M u u 6 - 2*M u u 8 + M u v 1 + M u v 2 - M u v 3 - M v v 3 - M v v 6 - M v v 7 - 4)
  simp only [rel0,rel2,rel4,rel10,rel11,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left1 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel1 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h0 (-1:ℤ)) (dvd_mul_of_dvd_right h.h1 (-1:ℤ))) (dvd_mul_of_dvd_right h.h2 (-2:ℤ))) h.h3) (dvd_mul_of_dvd_right h.h4 (-2:ℤ))) h.h5) h.h6) (dvd_mul_of_dvd_right h.h7 (-1:ℤ))) h.h9) h.h11) (M u u 2 + 2*M u u 3 + 2*M u u 4 + M u u 6 + 2*M u u 7 + 2*M u u 8 - M u v 1 + M u v 2 + 2*M u v 3 - M v v 1 - M v v 2 - M v v 7 - M v v 8 + 2)
  simp only [rel1,rel0,rel2,rel3,rel4,rel5,rel6,rel7,rel9,rel11,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left2 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel2 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h2 (-3:ℤ)) (dvd_mul_of_dvd_right h.h3 (2:ℤ))) (dvd_mul_of_dvd_right h.h4 (-2:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h10) (dvd_mul_of_dvd_right h.h12 (-3:ℤ))) h.h14) (M u u 2 + 2*M u u 3 + 2*M u u 4 + M u u 5 + 3*M u u 6 + 3*M u u 7 + 2*M u u 8 + 3*M u v 3 - M u v 4 - M v v 2 - M v v 7 - M v v 8 + 4)
  simp only [rel2,rel3,rel4,rel5,rel6,rel10,rel12,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left3 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel3 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h1 (2:ℤ)) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h4 (4:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) h.h6) (dvd_mul_of_dvd_right h.h12 (-2:ℤ))) h.h14) (M u u 4 + M u u 5 - M u u 6 - 3*M u u 8 + M u v 1 - M u v 3 - M u v 4 + M v v 1 + M v v 2 - M v v 3 - 2*M v v 6 - M v v 7 + 2*M v v 8 - 4)
  simp only [rel3,rel1,rel2,rel4,rel5,rel6,rel12,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left4 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel4 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h4 (3:ℤ)) h.h5) h.h6) h.h7) h.h8) h.h10) h.h14) (M u u 5 + M u u 6 + M u u 7 - M u u 8 - M u v 2 - M u v 4 - M v v 2 - M v v 6 - M v v 7 - M v v 8 - 2)
  simp only [rel4,rel5,rel6,rel7,rel8,rel10,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left5 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel5 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h3 (2:ℤ)) (dvd_mul_of_dvd_right h.h4 (2:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) h.h10) h.h14) (M u u 5 + 2*M u u 6 + 2*M u u 7 - M u v 2 + M u v 3 - M u v 4 - M v v 2 - M v v 6 - M v v 7 - 2)
  simp only [rel5,rel3,rel4,rel10,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left6 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel6 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h1 (dvd_mul_of_dvd_right h.h2 (2:ℤ))) h.h3) (dvd_mul_of_dvd_right h.h5 (-1:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) (dvd_mul_of_dvd_right h.h7 (-1:ℤ))) h.h8) h.h9) h.h10) h.h11) (dvd_mul_of_dvd_right h.h12 (-2:ℤ))) h.h14) (M u u 5 + M u u 6 + M u u 7 - M u u 8 - M u v 2 - 2*M u v 4 - M v v 2 - M v v 3 - M v v 6 - M v v 7 - M v v 8 - 2)
  simp only [rel6,rel1,rel2,rel3,rel5,rel7,rel8,rel9,rel10,rel11,rel12,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left7 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel7 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h1 (dvd_mul_of_dvd_right h.h2 (2:ℤ))) h.h3) (dvd_mul_of_dvd_right h.h4 (4:ℤ))) h.h5) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h7) h.h9) h.h11) (dvd_mul_of_dvd_right h.h12 (2:ℤ))) h.h14) (M u u 6 + 3*M u u 7 - M u u 8 - M u v 2 + M u v 3 - M u v 4 - M v v 2 - M v v 3 - 2*M v v 6 - 2*M v v 7 - 6)
  simp only [rel7,rel1,rel2,rel3,rel4,rel5,rel6,rel9,rel11,rel12,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left8 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel8 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h4 (4:ℤ)) (dvd_mul_of_dvd_right h.h7 (2:ℤ))) h.h8) h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h14) (M u u 6 + 3*M u u 7 - M u v 2 - M v v 2 - M v v 6 - M v v 7 - 2*M v v 8 - 4)
  simp only [rel8,rel4,rel7,rel10,rel12,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left9 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel9 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h0 (2:ℤ)) (dvd_mul_of_dvd_right h.h1 (2:ℤ))) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h3 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h9) h.h10) h.h14) (M u u 1 + M u u 2 + M u u 3 + 2*M u u 4 - M u u 6 - 2*M u u 8 + 2*M u v 1 - M u v 2 + M u v 3 + M v v 1 - M v v 2 - M v v 3 + M v v 4 - 2*M v v 6 - M v v 7 + M v v 8 - 5)
  simp only [rel9,rel0,rel1,rel2,rel3,rel6,rel10,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left10 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel10 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h1 (2:ℤ)) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) (M u u 2 + 3*M u u 3 + 2*M u u 4 - M u u 6 - 2*M u u 8 + M u v 1 + 2*M u v 3 + M u v 4 + M v v 1 - M v v 3 - 2*M v v 6 + M v v 8 - 6)
  simp only [rel10,rel1,rel2,rel6,rel12,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left11 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel11 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h1 (2:ℤ)) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h11) h.h14) (M u u 4 - M u u 6 - 2*M u u 8 + M u v 1 + M u v 4 + M v v 1 + M v v 2 - M v v 3 + M v v 4 - 2*M v v 6 - M v v 7 + M v v 8 - 4)
  simp only [rel11,rel1,rel2,rel6,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left12 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel12 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h2 h.h4) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h8) h.h10) h.h12) (- M u u 8 - M u v 3 - M v v 8 - 1)
  simp only [rel12,rel2,rel4,rel6,rel8,rel10,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left13 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel13 (E u) (O u v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h2 (2:ℤ)) (dvd_mul_of_dvd_right h.h3 (2:ℤ))) (dvd_mul_of_dvd_right h.h4 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h10) (dvd_mul_of_dvd_right h.h12 (2:ℤ))) (- M u u 6 - M u u 8 - M u v 2 + M u v 3 - M u v 4 - M v v 2 - M v v 6 + M v v 8 - 5)
  simp only [rel13,rel2,rel3,rel4,rel6,rel10,rel12,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma left14 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel14 (E u) (O u v) := by
  apply check (dvd_zero (8:ℤ)) (M u u 3 + M u u 4 + 2*M u v 3 + 2*M u v 4 + M v v 3 + M v v 4)
  simp only [rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma Valid.left {u v : List ℕ} (h : Valid u v) : Valid (E u) (O u v) :=
  ⟨left0 h,left1 h,left2 h,left3 h,left4 h,left5 h,left6 h,left7 h,left8 h,left9 h,left10 h,left11 h,left12 h,left13 h,left14 h⟩

lemma leftSign0 {u v : List ℕ} (h : Valid u v) :
    sign (read0 (E u) (O u v)) = -sign (read0 u v) := by
  apply negate
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h4 (-3:ℤ)) h.h5) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) (dvd_mul_of_dvd_right h.h7 (-1:ℤ))) h.h8) h.h10) (2*M u u 4 + 5*M u u 5 + 6*M u u 6 + 2*M u u 7 - M u v 3 - M v v 8 + 1)
  simp only [read0,rel4,rel5,rel6,rel7,rel8,rel10,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign1 {u v : List ℕ} (h : Valid u v) :
    sign (read1 (E u) (O u v)) = sign (read2 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (2*M u u 2 + 3*M u u 3 - M u u 4 - M u u 5 - M u v 1 + 2*M u v 2 + 3*M u v 3 + M u v 4)
  simp only [read1,read2,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign2 {u v : List ℕ} (h : Valid u v) :
    sign (read2 (E u) (O u v)) = sign (read4 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (2*M u u 2 + 2*M u u 3 + M u u 4 - M u u 5 - M u u 6 - M u v 0 + 2*M u v 2 + M u v 3 - M v v 1)
  simp only [read2,read4,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign3 {u v : List ℕ} (h : Valid u v) :
    sign (read3 (E u) (O u v)) = -sign (read5 u v) := by
  apply negate
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h2 (2:ℤ)) h.h3) (dvd_mul_of_dvd_right h.h4 (4:ℤ))) h.h5) h.h6) h.h8) h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) (dvd_mul_of_dvd_right h.h13 (-1:ℤ))) (M u u 1 + 2*M u u 2 - M u u 3 - 3*M u u 4 - M u u 5 - M u u 6 - 2*M u u 8 + M u v 1 - M u v 4 - M v v 2 - M v v 3 - M v v 4 - M v v 6 - 7)
  simp only [read3,read5,rel2,rel3,rel4,rel5,rel6,rel8,rel10,rel12,rel13,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign4 {u v : List ℕ} (h : Valid u v) :
    sign (read4 (E u) (O u v)) = sign (read0 u v) := by
  apply keep
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 (dvd_mul_of_dvd_right h.h1 (2:ℤ))) (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h4 (-3:ℤ))) h.h5) h.h6) h.h7) h.h10) h.h14) (M u u 1 + M u u 2 + 4*M u u 3 + 7*M u u 4 - 2*M u u 6 - 2*M u u 8 + 2*M u v 1 - M u v 4 + M v v 1 - M v v 3 - 2*M v v 6 - M v v 7 + M v v 8 - 2)
  simp only [read4,read0,rel0,rel1,rel2,rel4,rel5,rel6,rel7,rel10,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign5 {u v : List ℕ} (h : Valid u v) :
    sign (read5 (E u) (O u v)) = -sign (read2 u v) := by
  apply negate
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h1 (-1:ℤ)) (dvd_mul_of_dvd_right h.h2 (-2:ℤ))) (dvd_mul_of_dvd_right h.h3 (-1:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) h.h8) h.h9) h.h10) (M u u 1 + 3*M u u 2 + 2*M u u 3 - 2*M u u 4 - 2*M u u 5 + 4*M u v 2 + 2*M u v 3 + M v v 3 - M v v 7 - 2*M v v 8 + 1)
  simp only [read5,read2,rel1,rel2,rel3,rel5,rel8,rel9,rel10,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign6 {u v : List ℕ} (h : Valid u v) :
    sign (read6 (E u) (O u v)) = sign (read1 u v) := by
  apply keep
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 (dvd_mul_of_dvd_right h.h2 (4:ℤ))) (dvd_mul_of_dvd_right h.h3 (2:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h10) h.h14) (2*M u u 1 + M u u 2 + 2*M u u 3 + 3*M u u 4 - M u u 6 - 2*M u u 8 + 3*M u v 1 - M u v 2 - M u v 3 - M u v 4 + M v v 1 - M v v 2 - M v v 3 - 2*M v v 6 - M v v 7 + 2*M v v 8 - 4)
  simp only [read6,read1,rel0,rel2,rel3,rel5,rel6,rel10,rel14,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma leftSign7 {u v : List ℕ} (h : Valid u v) :
    sign (read7 (E u) (O u v)) = sign (read1 u v) := by
  apply keep
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h0 (-1:ℤ)) (dvd_mul_of_dvd_right h.h1 (2:ℤ))) (dvd_mul_of_dvd_right h.h2 (-1:ℤ))) (dvd_mul_of_dvd_right h.h4 (3:ℤ))) (dvd_mul_of_dvd_right h.h5 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h11) (dvd_mul_of_dvd_right h.h12 (3:ℤ))) (M u u 0 + M u u 1 + M u u 2 + 3*M u u 3 + 3*M u u 4 - M u u 8 + 2*M u v 0 + 2*M u v 1 - 2*M u v 2 - 2*M u v 3 + M v v 0 + M v v 1 - M v v 3 - M v v 6 - M v v 7 - M v v 8 - 3)
  simp only [read7,read1,rel0,rel1,rel2,rel4,rel5,rel6,rel11,rel12,ee,oo,eo,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right0 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel0 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add h.h0 h.h10) h.h11) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h14) (M u v 1 + M u v 2 + M u v 3 + M v v 1 + 2*M v v 2 + 3*M v v 3 + M v v 4 - M v v 6 - M v v 7 - 2*M v v 8 - 2)
  simp only [rel0,rel10,rel11,rel12,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right1 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel1 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h0 h.h1) (dvd_mul_of_dvd_right h.h4 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h8) h.h9) (dvd_mul_of_dvd_right h.h12 (-2:ℤ))) h.h13) (- M u u 8 - 2*M v v 3 - M v v 4 + M v v 5 + 2*M v v 6 - M v v 8)
  simp only [rel1,rel0,rel4,rel6,rel8,rel9,rel12,rel13,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right2 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel2 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h1 h.h2) (dvd_mul_of_dvd_right h.h4 (3:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h9) (dvd_mul_of_dvd_right h.h12 (-2:ℤ))) (dvd_mul_of_dvd_right h.h13 (-1:ℤ))) h.h14) (- M u u 6 - M u u 8 + 2*M u v 3 + M v v 3 + M v v 4 + M v v 5 - M v v 6 - 3*M v v 7 - M v v 8 - 2)
  simp only [rel2,rel1,rel4,rel6,rel9,rel12,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right3 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel3 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h1 (dvd_mul_of_dvd_right h.h2 (2:ℤ))) (dvd_mul_of_dvd_right h.h3 (-1:ℤ))) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h9) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h13) h.h14) (- M u u 8 + M u v 2 - M u v 3 + M v v 2 + M v v 3 + 3*M v v 4 + 2*M v v 5 - 2*M v v 6 - 3*M v v 7 - 2*M v v 8 - 2)
  simp only [rel3,rel1,rel2,rel6,rel9,rel12,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right4 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel4 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h2 h.h4) (dvd_mul_of_dvd_right h.h6 (-1:ℤ))) h.h8) h.h10) h.h12) (- M u u 8 - M u v 3 - M v v 8 - 1)
  simp only [rel4,rel2,rel6,rel8,rel10,rel12,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right5 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel5 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h2 (2:ℤ)) (dvd_mul_of_dvd_right h.h4 (2:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) (dvd_mul_of_dvd_right h.h12 (2:ℤ))) h.h14) (- M u u 6 - M u u 8 + M v v 5 + M v v 6 - 4)
  simp only [rel5,rel2,rel4,rel6,rel12,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right6 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel6 (O u v) (E v) := by
  apply check (dvd_add (dvd_add h.h3 (dvd_mul_of_dvd_right h.h13 (2:ℤ))) h.h14) (M u v 3 + M v v 3 + 2*M v v 4 + M v v 5 - 2*M v v 7 - M v v 8)
  simp only [rel6,rel3,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right7 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel7 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add h.h3 (dvd_mul_of_dvd_right h.h4 (4:ℤ))) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h8) h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h14) (- M u u 6 - M u u 8 - M u v 2 + M u v 3 - M v v 2 + M v v 3 + 2*M v v 4 + M v v 5 + M v v 7 - M v v 8 - 6)
  simp only [rel7,rel3,rel4,rel6,rel8,rel10,rel12,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right8 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel8 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h4 (4:ℤ)) (dvd_mul_of_dvd_right h.h6 (2:ℤ))) h.h8) h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h14) (- M u u 6 - M u u 8 - M u v 2 - M v v 2 + 3*M v v 7 - 5)
  simp only [rel8,rel4,rel6,rel10,rel12,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right9 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel9 (O u v) (E v) := by
  apply check (dvd_add (dvd_add (dvd_add (dvd_add h.h9 h.h10) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) (dvd_mul_of_dvd_right h.h13 (2:ℤ))) h.h14) (M u v 2 + M u v 3 + M v v 2 + 6*M v v 3 + 7*M v v 4 + 2*M v v 5 + 3*M v v 6 + 5*M v v 7 - 2)
  simp only [rel9,rel10,rel12,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right10 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel10 (O u v) (E v) := by
  apply check (dvd_add h.h10 (dvd_mul_of_dvd_right h.h13 (2:ℤ))) (M u v 2 + 3*M u v 3 + M u v 4 + M v v 2 + 5*M v v 3 + 5*M v v 4 + M v v 5 + M v v 6 + 3*M v v 7 + M v v 8)
  simp only [rel10,rel13,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right11 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel11 (O u v) (E v) := by
  apply check (dvd_add (dvd_add h.h11 (dvd_mul_of_dvd_right h.h13 (2:ℤ))) h.h14) (3*M v v 4 + 3*M v v 5 + 4*M v v 6 + 5*M v v 7 + M v v 8)
  simp only [rel11,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right12 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel12 (O u v) (E v) := by
  apply check (dvd_add (dvd_mul_of_dvd_right h.h12 (3:ℤ)) h.h13) (M v v 5 + M v v 6 + M v v 7 - 1)
  simp only [rel12,rel13,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right13 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel13 (O u v) (E v) := by
  apply check (dvd_add (dvd_mul_of_dvd_right h.h12 (2:ℤ)) (dvd_mul_of_dvd_right h.h13 (2:ℤ))) (2*M v v 5 + 4*M v v 6 + 2*M v v 7 - 1)
  simp only [rel13,rel12,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma right14 {u v : List ℕ} (h : Valid u v) : (8:ℤ) ∣ rel14 (O u v) (E v) := by
  apply check (dvd_zero (8:ℤ)) (2*M v v 5 + 8*M v v 6 + 8*M v v 7 + 2*M v v 8)
  simp only [rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma Valid.right {u v : List ℕ} (h : Valid u v) : Valid (O u v) (E v) :=
  ⟨right0 h,right1 h,right2 h,right3 h,right4 h,right5 h,right6 h,right7 h,right8 h,right9 h,right10 h,right11 h,right12 h,right13 h,right14 h⟩

lemma rightSign0 {u v : List ℕ} (h : Valid u v) :
    sign (read0 (O u v) (E v)) = sign (read1 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (M u u 2 + M u u 3 + M u v 2 + M u v 3 + M v v 2 + M v v 3)
  simp only [read0,read1,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign1 {u v : List ℕ} (h : Valid u v) :
    sign (read1 (O u v) (E v)) = sign (read3 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (- M u v 1 + 2*M u v 2 + 3*M u v 3 + M u v 4 + 2*M v v 2 + 3*M v v 3 - M v v 4 - M v v 5)
  simp only [read1,read3,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign2 {u v : List ℕ} (h : Valid u v) :
    sign (read2 (O u v) (E v)) = sign (read5 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (M u v 1 + M u v 2 + M u v 3 + M v v 1 + 2*M v v 2 - M v v 3 - 3*M v v 4 - M v v 5)
  simp only [read2,read5,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign3 {u v : List ℕ} (h : Valid u v) :
    sign (read3 (O u v) (E v)) = sign (read6 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (- M u u 1 - M u v 0 + 2*M u v 2 + M u v 3 + 2*M v v 2 + 2*M v v 3 + M v v 4 - M v v 5 - M v v 6)
  simp only [read3,read6,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign4 {u v : List ℕ} (h : Valid u v) :
    sign (read4 (O u v) (E v)) = sign (read1 u v) := by
  apply keep
  apply check (dvd_add (dvd_add (dvd_add h.h0 h.h10) (dvd_mul_of_dvd_right h.h13 (2:ℤ))) h.h14) (M u u 1 + 3*M u v 1 + 2*M v v 1 + M v v 2 + 3*M v v 3 + 3*M v v 4 - M v v 6 - M v v 7 - M v v 8)
  simp only [read4,read1,rel0,rel10,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign5 {u v : List ℕ} (h : Valid u v) :
    sign (read5 (O u v) (E v)) = sign (read3 u v) := by
  apply keep
  apply check (dvd_add (dvd_add (dvd_add (dvd_add h.h10 h.h11) (dvd_mul_of_dvd_right h.h12 (4:ℤ))) h.h13) h.h14) (- M u v 1 + M u v 2 + M u v 3 + M v v 2 + 2*M v v 3 + 4*M v v 4 + 7*M v v 5 + 2*M v v 6 - M v v 7 - 2*M v v 8 - 2)
  simp only [read5,read3,rel10,rel11,rel12,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign6 {u v : List ℕ} (h : Valid u v) :
    sign (read6 (O u v) (E v)) = sign (read7 u v) := by
  apply keep
  apply check (dvd_zero (8:ℤ)) (2*M u v 1 + 2*M u v 2 + 2*M u v 3 + M u v 4 + M v v 1 + M v v 2 + 5*M v v 3 + 7*M v v 4 + M v v 5 - M v v 6)
  simp only [read6,read7,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma rightSign7 {u v : List ℕ} (h : Valid u v) :
    sign (read7 (O u v) (E v)) = -sign (read7 u v) := by
  apply negate
  apply check (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h.h0 (2:ℤ)) h.h11) (dvd_mul_of_dvd_right h.h12 (-3:ℤ))) h.h13) h.h14) (2*M u v 1 - 2*M u v 3 - M u v 4 + M v v 1 + M v v 2 + 4*M v v 3 + 4*M v v 4 - 4*M v v 5 - 3*M v v 6 + 1)
  simp only [read7,rel0,rel11,rel12,rel13,rel14,ee,oo,oe,Nat.reduceAdd,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16]
  ring

lemma initial : Valid [0] (E [0]) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  have e9 : sternDiatomic 9=4 := by
    rw [show 9=2*4+1 by rfl,(stern_diatomic_double_pair 4).2]; norm_num [e4,e5]
  have e10 : sternDiatomic 10=3 := by
    exact (stern_diatomic_double_pair 5).1.trans e5
  have e11 : sternDiatomic 11=5 := by
    rw [show 11=2*5+1 by rfl,(stern_diatomic_double_pair 5).2]; norm_num [e5,e6]
  have e12 : sternDiatomic 12=2 := by
    exact (stern_diatomic_double_pair 6).1.trans e6
  have e13 : sternDiatomic 13=5 := by
    rw [show 13=2*6+1 by rfl,(stern_diatomic_double_pair 6).2]; norm_num [e6,e7]
  have e14 : sternDiatomic 14=3 := by
    exact (stern_diatomic_double_pair 7).1.trans e7
  have e15 : sternDiatomic 15=4 := by
    rw [show 15=2*7+1 by rfl,(stern_diatomic_double_pair 7).2]; norm_num [e7,e8]
  have e16 : sternDiatomic 16=1 := by
    exact (stern_diatomic_double_pair 8).1.trans e8
  constructor <;> norm_num [rel0,rel1,rel2,rel3,rel4,rel5,rel6,rel7,rel8,rel9,rel10,rel11,rel12,rel13,rel14,DiatomicOrigin.M,L,S_E,S_add,DiatomicLift.s,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16]

end DiatomicCount


namespace DiatomicCount
open DiatomicPair DiatomicOrigin

structure Vect where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

def add (x y : Vect) : Vect :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h⟩

def step (x : Vect) : Vect :=
  ⟨-x.a+x.b,x.c+x.d,x.e+x.f,-x.f+x.g,x.a+x.b,-x.c+x.d,x.b+x.h,x.b-x.h⟩

def start (u v : List ℕ) : Vect :=
  ⟨sign (read0 u v),sign (read1 u v),sign (read2 u v),sign (read3 u v),
   sign (read4 u v),sign (read5 u v),sign (read6 u v),sign (read7 u v)⟩

def total (u v : List ℕ) : ℕ → Vect
  | 0 => start u v
  | n+1 => step (total u v n)

lemma step_add (x y : Vect) : step (add x y) = add (step x) (step y) := by
  simp only [step,add,Vect.mk.injEq]
  omega

lemma binary {u v : List ℕ} (h : Valid u v) (n : ℕ) :
    total u v (n+1) = add (total (E u) (O u v) n) (total (O u v) (E v) n) := by
  induction n with
  | zero =>
    simp only [total,start,step,add,leftSign0 h,leftSign1 h,leftSign2 h,leftSign3 h,
      leftSign4 h,leftSign5 h,leftSign6 h,leftSign7 h,rightSign0 h,rightSign1 h,
      rightSign2 h,rightSign3 h,rightSign4 h,rightSign5 h,rightSign6 h,rightSign7 h,sub_eq_add_neg]
  | succ n ih =>
    rw [total,ih,step_add]
    rfl

def X (x : Vect) := -x.a+x.h
def Y (x : Vect) := -2*x.b+x.e+x.g
def Y' (x : Vect) := x.a+2*x.b-2*x.c-2*x.d+x.h
def Z (x : Vect) := 2*x.b+x.c+x.d+x.e+x.g
def Z' (x : Vect) := x.a+2*x.b+2*x.c+2*x.d+x.e+x.g+x.h
def form (p q r s t : ℤ) := p^2 + 2*q^2 + q*r + r^2 + 2*s^2 + t^2
def totalSq (x : Vect) := form (X x) (Y x) (Y' x) (Z x) (Z' x)

lemma growth (x : Vect) : totalSq (step x) ≤ 2*totalSq x := by
  have hx : X (step x) = -X x := by simp only [X,step]; ring
  have hy : Y (step x) = Y' x := by simp only [Y,Y',step]; ring
  have hy' : Y' (step x) = -2*Y x - Y' x := by simp only [Y,Y',step]; ring
  have hz : Z (step x) = Z' x := by simp only [Z,Z',step]; ring
  have hz' : Z' (step x) = 2*Z x := by simp only [Z,Z',step]; ring
  rw [totalSq,hx,hy,hy',hz,hz',totalSq]
  unfold form
  linarith [sq_nonneg (X x)]

lemma positive_form (p q r s t : ℤ) : 0 ≤ form p q r s t := by
  unfold form
  linarith [sq_nonneg p,sq_nonneg q,sq_nonneg (q+r),sq_nonneg r,sq_nonneg s,sq_nonneg t]

lemma control (x : Vect) : 2*x.a^2 ≤ totalSq x := by
  have h := positive_form (7*X x+7*x.a) (7*Y x) (7*Y' x-2*x.a) (7*Z x+3*x.a) (7*Z' x-5*x.a)
  have eq : form (7*X x+7*x.a) (7*Y x) (7*Y' x-2*x.a) (7*Z x+3*x.a) (7*Z' x-5*x.a) =
      49*totalSq x-100*x.a^2 := by
    have e : -7*X x+Y x+2*Y' x-6*Z x+5*Z' x=14*x.a := by
      unfold X Y Y' Z Z'
      ring
    unfold totalSq form
    linear_combination -14*x.a*e
  linarith [sq_nonneg x.a]

lemma bounded (z : ℤ) : -1 ≤ sign z ∧ sign z ≤ 1 := by
  unfold sign
  split_ifs <;> omega

lemma startBound (u v : List ℕ) : totalSq (start u v) ≤ 338 := by
  let x := start u v
  have ha : -1 ≤ x.a ∧ x.a ≤ 1 := bounded _
  have hb : -1 ≤ x.b ∧ x.b ≤ 1 := bounded _
  have hc : -1 ≤ x.c ∧ x.c ≤ 1 := bounded _
  have hd : -1 ≤ x.d ∧ x.d ≤ 1 := bounded _
  have he : -1 ≤ x.e ∧ x.e ≤ 1 := bounded _
  have hg : -1 ≤ x.g ∧ x.g ≤ 1 := bounded _
  have hh : -1 ≤ x.h ∧ x.h ≤ 1 := bounded _
  have lim (w s : ℤ) (l : -s ≤ w) (r : w ≤ s) : w^2 ≤ s^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ s+w by omega)]
  have h₁ := lim (X x) 2 (by unfold X; omega) (by unfold X; omega)
  have h₂ := lim (Y x) 4 (by unfold Y; omega) (by unfold Y; omega)
  have h₃ := lim (Y' x) 8 (by unfold Y'; omega) (by unfold Y'; omega)
  have h₄ := lim (Z x) 6 (by unfold Z; omega) (by unfold Z; omega)
  have h₅ := lim (Z' x) 10 (by unfold Z'; omega) (by unfold Z'; omega)
  change totalSq x ≤ _
  unfold totalSq form
  linarith [sq_nonneg (Y x - Y' x)]

lemma scaled (u v : List ℕ) (n : ℕ) : totalSq (total u v n) ≤ 338*2^n := by
  induction n with
  | zero => simpa only [total,pow_zero,mul_one] using startBound u v
  | succ n ih =>
    rw [total,pow_succ]
    linarith [growth (total u v n)]

lemma lower (u v : List ℕ) (r : ℕ) : -(13*2^r) ≤ (total u v (2*r)).a := by
  have h := scaled u v (2*r)
  rw [show (2:ℤ)^(2*r) = (2^r)^2 by rw [← pow_mul,Nat.mul_comm 2 r]] at h
  have h' := control (total u v (2*r))
  by_contra! hn
  have he : 0 < (2:ℤ)^r := by positivity
  nlinarith [mul_pos (show 0 < -(13*2^r)-(total u v (2*r)).a by omega)
    (show 0 < 13*2^r-(total u v (2*r)).a by omega)]

lemma existsValid (k : ℕ) (hk : 1 ≤ k) : ∃ u v, Pair k u v ∧ Valid u v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k
      exact ⟨_,_,DiatomicPair.start.oddPair,initial⟩
    obtain ⟨u,v,hu,hh⟩ := ih (k/2) (by omega) (by omega)
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
    · exact ⟨_,_,h.symm ▸ hu.evenPair,hh.left⟩
    · exact ⟨_,_,h.symm ▸ hu.oddPair,hh.right⟩

lemma readout (u v : List ℕ) : energy u = read0 u v := by
  simp only [energy,J,read0,DiatomicOrigin.M,L,S_add,S_mul]

end DiatomicCount

namespace DiatomicCount
open DiatomicPair Finset
noncomputable section

def missing (n : ℕ) : ℤ := if H n = 0 then 1 else 0
def gap (n : ℕ) : ℤ := 8 * (∑ i ∈ range n, missing i) - (n:ℤ)

lemma first {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (h : Pair k u v) :
    gap (4*k+4) ≤ gap (4*k) - 4 * (total u v 0).a := by
  have h₂ : H (4*k+2) ≠ 0 :=
    stern_diatomic_hankel_binary_windows 0 k 1 _ hk (by decide) (.inr (by simp))
  have h₃ : H (4*k+3) ≠ 0 :=
    stern_diatomic_hankel_binary_windows 0 (k+1) 1 _ (by omega) (by decide) (.inl (by simp; omega))
  have ha : missing (4*k+2) = 0 := if_neg h₂
  have hb : missing (4*k+3) = 0 := if_neg h₃
  have hc : missing (4*k)+missing (4*k+1) ≤ 1 := by
    rcases consecutive k hk with e|e <;> unfold missing <;> simp only [if_neg e] <;> split <;> omega
  have hs : (total u v 0).a = sign (energy u) := by rw [readout u v]; rfl
  have hd : 2*(missing (4*k)+missing (4*k+1)) ≤ 1 - sign (energy u) := by
    by_cases he : (8:ℤ) ∣ energy u + 4
    · have hf : energy u%8=4 := by omega
      simp only [sign,if_pos hf]
      omega
    · have hp : H (4*k) ≠ 0 ∧ H (4*k+1) ≠ 0 := by
        have hv := certify hk h.1 he 0
        unfold passes at hv
        rw [show (2:ℕ)^0=1 by rfl, Nat.mul_one,Nat.mul_one,Nat.sub_add_cancel (show 1≤4*k by omega)] at hv
        exact hv
      have h₀ : missing (4*k)=0 := if_neg hp.1
      have h₁ : missing (4*k+1)=0 := if_neg hp.2
      have := bounded (energy u)
      omega
  have hh : gap (4*k+4)=gap (4*k) + 8*(missing (4*k)+missing (4*k+1))-4 := by
    unfold gap
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ha,hb]
    push_cast
    ring
  omega

lemma interval {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (h : Pair k u v)
    (hc : Valid u v) (n : ℕ) :
    gap (4*((k+1)*2^n)) ≤ gap (4*(k*2^n)) - 4*(total u v n).a := by
  induction n generalizing k u v with
  | zero =>
    rw [pow_zero,mul_one,mul_one,show 4*(k+1)=4*k+4 by omega]
    exact first hk h
  | succ n ih =>
    have h₁ := ih (by omega : 1≤2*k) h.evenPair hc.left
    have h₂ := ih (by omega : 1≤2*k+1) h.oddPair hc.right
    rw [show (k+1)*2^(n+1)=(2*k+1+1)*2^n by ring,show k*2^(n+1)=2*k*2^n by ring,
      binary hc n]
    dsimp only [add]
    omega

def width (r : ℕ) := 4*4^r
lemma width0 : width 0=4 := by rfl
lemma widthS (r : ℕ) : width (r+1) = 4*width r := by unfold width; ring

lemma full (k r : ℕ) (hk : 1 ≤ k) :
    gap ((k+1)*width r) ≤ gap (k*width r)+52*(2:ℤ)^r := by
  obtain ⟨u,v,hu,hc⟩ := existsValid k hk
  have hi := interval hk hu hc (2*r)
  have ha := lower u v r
  have hw (k : ℕ) : 4*(k*2^(2*r))=k*width r := by
    rw [pow_mul,width,show (2:ℕ)^2=4 by rfl]
    ring
  rw [hw,hw] at hi
  omega

lemma uniform (k r : ℕ) :
    gap ((k+1)*width r) ≤ gap (k*width r)+156*(2:ℤ)^r := by
  by_cases hk : k=0
  · subst k
    simp only [zero_add,one_mul,zero_mul]
    induction r with
    | zero =>
      rw [width0,pow_zero]
      norm_num [gap,sum_range_succ]
      have h (n : ℕ) : missing n ≤ 1 := by unfold missing; split <;> omega
      have a := h 0
      have b := h 1
      have c := h 2
      have d := h 3
      omega
    | succ r ih =>
      have a := full 1 r (by decide)
      have b := full 2 r (by decide)
      have c := full 3 r (by decide)
      norm_num at a b c
      rw [widthS,pow_succ]
      omega
  · have := full k r (by omega)
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    omega

lemma partialBound (r k n : ℕ) (hl : k*width r ≤ n) (hu : n ≤ (k+1)*width r) :
    gap n ≤ gap (k*width r)+468*(2:ℤ)^r := by
  induction r generalizing k with
  | zero =>
    rw [width0] at hl hu ⊢
    have hstep (m : ℕ) : gap (m+1) ≤ gap m + 7 := by
      have h : missing m ≤ 1 := by unfold missing; split <;> omega
      unfold gap
      rw [sum_range_succ,Nat.cast_succ]
      omega
    have h₀ := hstep (k*4)
    have h₁ := hstep (k*4+1)
    have h₂ := hstep (k*4+2)
    have h₃ := hstep (k*4+3)
    rw [show k*4+1+1=k*4+2 by omega] at h₁
    rw [show k*4+2+1=k*4+3 by omega] at h₂
    rw [show k*4+3+1=k*4+4 by omega] at h₃
    rw [pow_zero]
    rcases (show n=k*4 ∨ n=k*4+1 ∨ n=k*4+2 ∨ n=k*4+3 ∨ n=k*4+4 by omega)
      with h|h|h|h|h <;> rw [h] <;> omega
  | succ r ih =>
    have lo : k*width (r+1) = (4*k)*width r := by rw [widthS]; ring
    have hi : (k+1)*width (r+1) = (4*k+3+1)*width r := by rw [widthS]; ring
    rw [lo] at hl ⊢
    rw [hi] at hu
    rw [pow_succ]
    have a := uniform (4*k) r
    have b := uniform (4*k+1) r
    have c := uniform (4*k+2) r
    rw [show 4*k+1+1=4*k+2 by omega] at b
    rw [show 4*k+2+1=4*k+3 by omega] at c
    have hp : 0 ≤ (2:ℤ)^r := by positivity
    by_cases h₁ : n ≤ (4*k+1)*width r
    · have := ih (4*k) hl h₁
      omega
    by_cases h₂ : n ≤ (4*k+2)*width r
    · have := ih (4*k+1) (by omega) h₂
      omega
    by_cases h₃ : n ≤ (4*k+3)*width r
    · have := ih (4*k+2) (by omega) h₃
      omega
    have := ih (4*k+3) (by omega) hu
    omega

end
end DiatomicCount

theorem stern_diatomic_shift_one_density (r n : ℕ) (hn : n ≤ 4*4^r) :
    8 * (∑ i ∈ Finset.range n, if
        (show Matrix (Fin i) (Fin i) ℚ from
          fun a b => (sternDiatomic (a.val + b.val + 1) : ℚ)).det = 0 then (1:ℤ) else 0) ≤
      (n:ℤ) + 468 * 2^r := by
  have h := DiatomicCount.partialBound r 0 n (by simp) (by simpa [DiatomicCount.width] using hn)
  rw [zero_mul,DiatomicCount.gap,DiatomicCount.gap,Finset.range_zero,
    Finset.sum_empty,Nat.cast_zero] at h
  change 8*(∑ i ∈ Finset.range n,DiatomicCount.missing i) ≤ _
  omega
