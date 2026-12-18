import AFTD.Prelude
import AFTD.Kb.Tcs.NotQubitMinimumDiagonalCommutatorNonnegative
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.G

/-!
# qubit_five_column_zero_energy_gap

Topic: quantum   Node: 63f0726d5bc1

Provenance: original. Related work: OP-3544, from the rank-two objective of arXiv:2612.14414 equation (3). This concerns the simultaneous zero-diagonal basis used in the reduction. The source gives scalar two-dimensional compressions through n−2 observables. The related rank-one measurement formulation in arXiv:2601.21801 motivates comparing general resolutions with orthonormal bases. Here the observables are unrestricted trace-orthonormal traceless Hermitian matrices. IN-2217, experiment 66784, using the sharp basis minimum of not_qubit_minimum_diagonal_commutator_nonnegative.

There exist a family A indexed by Fin 3 of complex 4 by 4 matrices and a complex 4 by 5 matrix X with all the following properties. Each A a is Hermitian and has trace zero. For all a and b the trace of (A a)(A b) is 1 if a=b and 0 otherwise. Writing Xᴴ for conjugate transpose, XXᴴ is the complex scalar 240 times the 4 by 4 identity matrix, and for all a and all column indices j in Fin 5 the (j,j) entry of Xᴴ(A a)X equals zero. In the standard coordinate basis itself, the sum over a in Fin 3 and i in Fin 4 of Complex.normSq of the (i,i) entry of A a equals 2/123. Moreover, for every complex 4 by 4 matrix U with UᴴU=I, that same sum in the standard basis is less than or equal to the sum over a and i of Complex.normSq of the (i,i) entry of Uᴴ(A a)U. These last two sums are QFlat.diagMass of A and of QFlat.changeBasis A U, respectively, in dimension four.
-/

namespace QFive
open QCount Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def frame (a b c d r s t : ℝ) : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    if i=0 then (if j=0 ∨ j=1 then a else 0)
    else if i=1 then
      if j=0 then b else if j=1 then -b else if j=2 then (c:ℂ)+d
        else if j=3 then (r:ℂ)-s+t else (r:ℂ)-s-t
    else if i=2 then
      if j=0 then -b else if j=1 then b else if j=2 then (c:ℂ)-d
        else if j=3 then (r:ℂ)+s+t else (r:ℂ)+s-t
    else if j=0 ∨ j=1 then 0 else if j=2 then c else if j=3 then (r:ℂ)-2*t else (r:ℂ)+2*t

attribute [local simp] f40 f41 f42 f43 f44 f30 f31 r40 r41 r42 r43 r44 r30 r31
@[local simp] lemma h01 : (0:Fin 5) ≠ 1 := by decide
@[local simp] lemma h02 : (0:Fin 5) ≠ 2 := by decide
@[local simp] lemma h03 : (0:Fin 5) ≠ 3 := by decide
@[local simp] lemma h04 : (0:Fin 5) ≠ 4 := by decide
@[local simp] lemma h10 : (1:Fin 5) ≠ 0 := by decide
@[local simp] lemma h12 : (1:Fin 5) ≠ 2 := by decide
@[local simp] lemma h13 : (1:Fin 5) ≠ 3 := by decide
@[local simp] lemma h14 : (1:Fin 5) ≠ 4 := by decide
@[local simp] lemma h20 : (2:Fin 5) ≠ 0 := by decide
@[local simp] lemma h21 : (2:Fin 5) ≠ 1 := by decide
@[local simp] lemma h23 : (2:Fin 5) ≠ 3 := by decide
@[local simp] lemma h24 : (2:Fin 5) ≠ 4 := by decide
@[local simp] lemma h30 : (3:Fin 5) ≠ 0 := by decide
@[local simp] lemma h31 : (3:Fin 5) ≠ 1 := by decide
@[local simp] lemma h32 : (3:Fin 5) ≠ 2 := by decide
@[local simp] lemma h34 : (3:Fin 5) ≠ 4 := by decide
@[local simp] lemma h40 : (4:Fin 5) ≠ 0 := by decide
@[local simp] lemma h41 : (4:Fin 5) ≠ 1 := by decide
@[local simp] lemma h42 : (4:Fin 5) ≠ 2 := by decide
@[local simp] lemma h43 : (4:Fin 5) ≠ 3 := by decide

lemma four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
lemma five (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert

variable (a b c d r s t : ℝ)
   (ha : a^2=120) (hb : b^2=15) (hc : c^2=24) (hd : d^2=63)
   (hr : r^2=28) (hs : s^2=27/2) (ht : t^2=20) (he : c*d=2*r*s)

include ha hb hc hd hr hs ht he in
lemma scale :
    frame a b c d r s t * (frame a b c d r s t)ᴴ = (240:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ) := by
  have g (i j : Fin 4) :
      (frame a b c d r s t * (frame a b c d r s t)ᴴ) i j =
        ((240:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ)) i j := by
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_five,frame, Matrix.one_apply,Complex.ext_iff,Complex.star_def] <;>
      linarith
  exact Matrix.ext g

include ha hb hc hd hr hs ht in
lemma vanish (w z : ℝ) (k : Fin 3) (j : Fin 5) :
    ((frame a b c d r s t)ᴴ * fam w z k * frame a b c d r s t) j j = 0 := by
  have ha' : (a:ℂ)^2=120 := by exact_mod_cast ha
  have hb' : (b:ℂ)^2=15 := by exact_mod_cast hb
  have hc' : (c:ℂ)^2=24 := by exact_mod_cast hc
  have hd' : (d:ℂ)^2=63 := by exact_mod_cast hd
  have hr' : (r:ℂ)^2=28 := by exact_mod_cast hr
  have hs' : (s:ℂ)^2=27/2 := by rw [← Complex.ofReal_pow,hs]; norm_num
  have ht' : (t:ℂ)^2=20 := by exact_mod_cast ht
  fin_cases k <;> rcases five j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four,frame,fam,edge,block,map_ofNat] <;>
    ring_nf <;> norm_num [ha',hb',hc',hd',hr',hs',ht'] <;> ring

end
end QFive

theorem qubit_five_column_zero_energy_gap :
    ∃ (A : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 5) ℂ),
    (∀ a, (A a).IsHermitian) ∧ (∀ a, (A a).trace = 0) ∧
    (∀ a b, (A a * A b).trace = if a=b then 1 else 0) ∧
    X * X.conjTranspose = (240:ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ) ∧
    (∀ a j, (X.conjTranspose * A a * X) j j = 0) ∧
    QFlat.diagMass (n:=4) A = 2/123 ∧
    (∀ U : Matrix (Fin 4) (Fin 4) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass (n:=4) A ≤ QFlat.diagMass (QFlat.changeBasis (n:=4) A U)) := by
  let w : ℝ := Real.sqrt (1/6)
  let z : ℝ := Real.sqrt (1/82)
  have hw : w^2=1/6 := Real.sq_sqrt (by norm_num)
  have hz : z^2=1/82 := Real.sq_sqrt (by norm_num)
  let a := Real.sqrt 120
  let b := Real.sqrt 15
  let c := Real.sqrt 24
  let d := Real.sqrt 63
  let r := Real.sqrt 28
  let s := Real.sqrt (27/2)
  let t := Real.sqrt 20
  have ha : a^2=120 := Real.sq_sqrt (by norm_num)
  have hb : b^2=15 := Real.sq_sqrt (by norm_num)
  have hc : c^2=24 := Real.sq_sqrt (by norm_num)
  have hd : d^2=63 := Real.sq_sqrt (by norm_num)
  have hr : r^2=28 := Real.sq_sqrt (by norm_num)
  have hs : s^2=27/2 := Real.sq_sqrt (by norm_num)
  have ht : t^2=20 := Real.sq_sqrt (by norm_num)
  have he : c*d=2*r*s := by
    have eq : (c*d)^2=(2*r*s)^2 := by rw [mul_pow,mul_pow,mul_pow,hc,hd,hr,hs]; norm_num
    have hp : 0 < c*d+2*r*s := by unfold c d r s; positivity
    nlinarith [mul_eq_zero.mp (show (c*d-2*r*s)*(c*d+2*r*s)=0 by nlinarith) |>.resolve_right hp.ne']
  exact ⟨QCount.fam w z,QFive.frame a b c d r s t,QCount.herm w z,QCount.traceless w z,
    QCount.gram w z hw hz, QFive.scale a b c d r s t ha hb hc hd hr hs ht he,
    QFive.vanish a b c d r s t ha hb hc hd hr hs ht w z,
    QCount.old w z hz,QCount.least w z hw hz⟩
