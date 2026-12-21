import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_two_sided_energy

Topic: quantum   Node: 04195c210bf6

Provenance: helper lemma. Helper for the two-sided and unitary symmetry bounds on OP-4066. Extends the per-observable energy computation in flat_observable_triple_energy to arbitrary test matrices on both sides.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Let P(Z) be the sum over j of trace(A j times Z) times A j, E(Z) the real part of trace(Zᴴ Z), and t=cr. For every pair of traceless complex r by r matrices X,Y write B i=A i times X plus Y times A i. Then the sum over i of r times (E(B i) minus E(P(B i))) minus the squared modulus of trace(B i), with both terms inside the sum, equals (r−2(t+1)) times (t(E(X)+E(Y))+E(P(X))+E(P(Y))) plus t E(X+Y−P(X+Y)) plus (r−t+1) E(P(X−Y)) plus r times the sum of E(P(A i times X minus Y times A i)).
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatAction
open QUniform
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def energy (Z : Mat r) : ℝ := (Zᴴ * Z).trace.re

lemma part_coeff (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (Z : Mat r) (j : Fin m) : (A j * part A Z).trace = (A j * Z).trace := by
  simp [part,Matrix.mul_sum,Matrix.mul_smul,trace_sum,hg]

lemma part_proj (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (Z : Mat r) : part A (part A Z) = part A Z := by
  unfold part at *
  simp [Matrix.mul_sum,Matrix.mul_smul,trace_sum,hg]

lemma self (Z Y : Mat r) : (part A Z * Y).trace = (Z * part A Y).trace := by
  simp only [part,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm Z,mul_comm]

lemma part_star (ha : ∀ i, (A i).IsHermitian) (Z : Mat r) :
    (part A Z)ᴴ = part A Zᴴ := by
  simp only [part,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [(ha i).eq,← Matrix.trace_conjTranspose,conjTranspose_mul,(ha i).eq,Matrix.trace_mul_comm]

lemma project (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Z : Mat r) :
    (Zᴴ * part A Z).trace = ((part A Z)ᴴ * part A Z).trace := by
  rw [part_star ha,self,part_proj hg]

lemma part_zero (A : Fam r m) : part A 0 = 0 := by simp [part]

lemma part_sub (A : Fam r m) (Z Y : Mat r) :
    part A (Z-Y) = part A Z - part A Y := by
  simp [part,Matrix.mul_sub,trace_sub,sub_smul,sum_sub_distrib]

lemma part_add (A : Fam r m) (Z Y : Mat r) :
    part A (Z+Y) = part A Z + part A Y := by
  simp [part,Matrix.mul_add,trace_add,add_smul,sum_add_distrib]

lemma part_scale (A : Fam r m) (a : ℂ) (Z : Mat r) :
    part A (a • Z) = a • part A Z := by
  simp [part,Matrix.mul_smul,smul_sum,smul_smul]

lemma eigen (h : flat A c) (Z : Mat r) (hz : Z.trace = 0) :
    avg A Z = (c:ℂ) • Z - part A Z := by
  have hh := channel h Z
  rw [hz,zero_smul,add_zero] at hh
  exact eq_sub_of_add_eq hh

open scoped ComplexOrder
lemma ec (Z : Mat r) : (energy Z : ℂ) = (Zᴴ * Z).trace := by
  have hz := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  apply Complex.ext
  · simp [energy]
  · exact hz.2

lemma ep (Z : Mat r) : 0 ≤ energy Z :=
  (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg.1

lemma en {Z : Mat r} (hz : Z ≠ 0) : 0 < energy Z := by
  refine (ep Z).lt_of_ne ?_
  intro he
  apply hz
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [← ec,← he]
  simp

lemma esc (Z : Mat r) (a : ℂ) : energy (a • Z) = Complex.normSq a * energy Z := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,ec,ec,Complex.normSq_eq_conj_mul_self,conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,Complex.star_def]
  simp only [smul_eq_mul,mul_assoc]

lemma es (Z : Mat r) : energy Zᴴ = energy Z := by
  rw [energy,energy,conjTranspose_conjTranspose,trace_mul_comm]

lemma projnorm (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Z : Mat r) :
    energy (Z - part A Z) = energy Z - energy (part A Z) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,ec,ec,ec,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,project ha hg]
  rw [part_star ha,self,self,part_proj hg]
  ring

lemma para (Z Y : Mat r) :
    energy (Z-Y) + energy (Z+Y) = 2*(energy Z + energy Y) := by
  simp only [energy,conjTranspose_sub,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

lemma collapse_all (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (Z : Mat r) :
    ∑ i, A i * part A (A i * Z) =
      ((c:ℂ)*(c*r+1)) • Z + (2*(c:ℂ)-1) • part A Z + ((c:ℂ)*(1-c)*Z.trace) • (1:Mat r) := by
  have step (i : Fin m) : A i * part A (A i * Z) =
      (c:ℂ) • (A i * A i * Z + (A i * Z).trace • A i) -
      A i * avg A (A i * Z) := by
    rw [eq_sub_of_add_eq' (channel h _),Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc]
  have sw : ∑ i, A i * avg A (A i * Z) = ((c:ℂ)-1) • avg A Z := by
    simp only [avg,Matrix.mul_sum,← Matrix.mul_assoc]
    rw [sum_comm,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Matrix.sum_mul,← Matrix.sum_mul,← avg,QUniform.diff h ht hg,Matrix.smul_mul,
      Matrix.smul_mul]
  simp_rw [step]
  rw [sum_sub_distrib,← smul_sum,sum_add_distrib,← Matrix.sum_mul,size h ht,
    Matrix.smul_mul,Matrix.one_mul,sw,eq_sub_of_add_eq (channel h Z)]
  change _ • (_ + part A Z) - _ = _
  rw [smul_add,smul_sub]
  module

lemma general (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Z : Mat r) :
    ∑ i, energy (part A (A i * Z)) =
    c*(c*r+1)*energy Z+(2*c-1)*energy (part A Z)+c*(1-c)*Complex.normSq Z.trace := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_natCast,ec,← project ha hg,
    conjTranspose_mul,fun i => (ha i).eq,Matrix.mul_assoc]
  rw [← trace_sum,← Matrix.mul_sum,collapse_all h ht hg Z,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_add,
    trace_smul,trace_smul,trace_smul,trace_conjTranspose,Complex.star_def,
    Complex.normSq_eq_conj_mul_self]
  simp only [smul_eq_mul]
  ring

lemma genR (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Z : Mat r) :
    ∑ i, energy (part A (Z * A i)) =
    c*(c*r+1)*energy Z+(2*c-1)*energy (part A Z)+c*(1-c)*Complex.normSq Z.trace := by
  have hh := general h ha ht hg Zᴴ
  rw [es,← part_star ha,es,trace_conjTranspose,Complex.star_def,Complex.normSq_conj] at hh
  rw [← hh]
  exact sum_congr rfl fun i _ => by rw [← es,part_star ha,conjTranspose_mul,(ha i).eq]

lemma diag_cross (X Y : Mat r) :
    energy (X+Y) = energy X + energy Y + (Xᴴ*Y).trace.re + (Yᴴ*X).trace.re := by
  simp only [energy,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re]
  ring

lemma mix (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X Y : Mat r) :
    (Xᴴ*part A Y).trace = ((part A X)ᴴ*part A Y).trace := by
  rw [part_star ha,self,part_proj hg]

lemma cross (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X Y : Mat r) (hy : Y.trace = 0) :
    ∑ i, ((A i * X)ᴴ * (Y * A i)).trace.re =
      c*(Xᴴ*Y).trace.re - ((part A X)ᴴ*part A Y).trace.re := by
  simp only [conjTranspose_mul,fun i => (ha i).eq,← Complex.re_sum,← trace_sum,
    Matrix.mul_assoc,← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (A _) Y]
  rw [← avg,eigen h _ hy,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,mix ha hg]
  simp

lemma sumsL (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (X : Mat r) :
    ∑ i, energy (A i*X) = c*(r+1)*energy X := by
  simp only [energy,conjTranspose_mul,fun i => (ha i).eq,← Complex.re_sum,← trace_sum,
    Matrix.mul_assoc,← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (A _) (A _)]
  rw [← Matrix.sum_mul,size h ht,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,trace_smul]
  simp

lemma total (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (X Y : Mat r) (hx : X.trace=0) (hy : Y.trace=0) :
    ∑ i, energy (A i * X+Y*A i) =
      c*r*(energy X + energy Y)+(2*c-1)*(energy (part A X)+energy (part A Y)) +
      c * energy (X+Y - part A (X+Y)) + (1-c)*energy (part A (X-Y)) := by
  have rw1 (i : Fin m) : energy (Y * A i) = energy (A i * Yᴴ) := by
    rw [← es,conjTranspose_mul,(ha i).eq]
  have rw2 (i : Fin m) :
      ((Y*A i)ᴴ*(A i*X)).trace = ((A i*Y)ᴴ*(X*A i)).trace := by
    rw [conjTranspose_mul,conjTranspose_mul,(ha i).eq,Matrix.mul_assoc (A i),
      Matrix.trace_mul_comm (A i)]
    simp only [Matrix.mul_assoc]
  simp_rw [diag_cross (A _ * X),rw1,rw2,sum_add_distrib]
  rw [sumsL h ha ht,sumsL h ha ht,es,cross h ha hg X Y hy,cross h ha hg Y X hx,
    projnorm ha hg,part_add,part_sub,eq_sub_of_add_eq (para (part A X) (part A Y))]
  rw [diag_cross,diag_cross]
  ring
lemma ptrace (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X Y : Mat r) :
    ∑ i, Complex.normSq (A i * X + Y * A i).trace =
      2*(energy (part A X)+energy (part A Y)) - energy (part A (X-Y)) := by
  have eq (i : Fin m) : (A i * X + Y * A i).trace = (A i * (X+Y)).trace := by
    rw [Matrix.mul_add,trace_add,trace_add,trace_mul_comm Y]
  simp_rw [eq]
  have e : ∑ i, Complex.normSq (A i * (X+Y)).trace = energy (part A (X+Y)) := by
    apply Complex.ofReal_injective
    rw [ec,← project ha hg,FlatThird.test_part ha,Complex.ofReal_sum]
  rw [e,part_add,part_sub,eq_sub_of_add_eq' (para (part A X) (part A Y))]

lemma products (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (X Y : Mat r) (hx : X.trace=0) (hy : Y.trace=0) :
    (∑ i, energy (part A (A i * X+Y*A i))) =
      2*c*(c*r+1)*(energy X + energy Y)+2*(2*c-1)*(energy (part A X)+energy (part A Y)) -
      ∑ i, energy (part A (A i * X-Y*A i)) := by
  have he := sum_congr (s₁ := univ) rfl fun i _ =>
    para (part A (A i * X)) (part A (Y*A i))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,general h ha ht hg X,
    genR h ha ht hg Y] at he
  simp only [hx,hy,map_zero,mul_zero,add_zero] at he
  simp_rw [part_add,part_sub]
  linear_combination he

lemma balance (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (X Y : Mat r) (hx : X.trace=0) (hy : Y.trace=0) :
    ∑ i, ((r:ℝ)*(energy (A i * X+Y*A i) - energy (part A (A i * X+Y*A i))) -
        Complex.normSq (A i * X + Y * A i).trace) =
      (r-2*(c*r+1))*(c*r*(energy X + energy Y)+(energy (part A X)+energy (part A Y))) +
      c*r * energy (X+Y - part A (X+Y)) + (r-c*r+1)*energy (part A (X-Y)) +
      r*(∑ i, energy (part A (A i * X-Y*A i))) := by
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,total h ha ht hg X Y hx hy,
    products h ha ht hg X Y hx hy,ptrace ha hg]
  ring

lemma fix (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {B : Mat r} (hb : B ∈ Submodule.span ℂ (Set.range A)) : part A B = B := by
  induction hb using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simp [part,hg,ite_smul]
  | zero => exact part_zero _
  | add x y _ _ ex ey => rw [part_add,ex,ey]
  | smul a x _ ex => rw [part_scale,ex]

lemma scalar (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    {B : Mat r} {a : ℂ} (hb : B-a • (1:Mat r) ∈ Submodule.span ℂ (Set.range A)) :
    (r:ℝ)*(energy B-energy (part A B))-Complex.normSq B.trace = 0 := by
  have hf := fix hg hb
  have hi : part A (1:Mat r) = 0 := by simp [part,ht]
  rw [part_sub,part_scale,hi,smul_zero,sub_zero] at hf
  have hz : (part A B).trace = 0 := by simp [part,trace_sum,ht]
  rw [hf,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at hz
  have et : energy (1 : Mat r) = r := by simp [energy]
  rw [← projnorm ha hg,hf,sub_sub_cancel,esc,et,sub_eq_zero.mp hz,Complex.normSq_mul]
  simp
  <;> ring
end
end FlatAction

theorem flat_observable_two_sided_energy {r m : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (X Y : Matrix (Fin r) (Fin r) ℂ) (hx : X.trace = 0) (hy : Y.trace = 0) :
    let P := fun Z : Matrix (Fin r) (Fin r) ℂ => ∑ j, (A j * Z).trace • A j
    let E := fun Z : Matrix (Fin r) (Fin r) ℂ => (Z.conjTranspose * Z).trace.re
    ∑ i, ((r:ℝ)*(E (A i * X+Y*A i) - E (P (A i * X+Y*A i))) -
        Complex.normSq (A i * X + Y * A i).trace) =
      (r-2*(c*r+1))*(c*r*(E X + E Y)+(E (P X)+E (P Y))) +
      c*r * E (X+Y - P (X+Y)) + (r-c*r+1)*E (P (X-Y)) +
      r*(∑ i, E (P (A i * X-Y*A i))) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  exact FlatAction.balance h ha ht hg X Y hx hy
