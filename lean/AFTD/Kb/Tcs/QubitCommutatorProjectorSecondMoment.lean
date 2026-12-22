import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# qubit_commutator_projector_second_moment

Topic: quantum   Node: 7e8ae46c03dc

Provenance: helper lemma. Helper for OP-3544 and qubit_extremal_commutator_energy_five_halves_lt. The objective is arXiv:2612.14414 Eq. (3).

Let A consist of n−1 trace-orthonormal traceless Hermitian n by n matrices, n≥1. For each matrix Y set L_B(Y) = tr(BY)B − BYB and K(Y) = L_I(Y) + n times the sum of L_B(Y) over the probes B. Let X_p satisfy X_p B X_p = tr(B X_p) X_p for every matrix B, with weights w_p integrating tr(B X_p) tr(C X_p) to tr(B)tr(C) + tr(BC). Then the weighted sum of tr(K(X_p)²) + tr(K(X_p))² is n² times the ordered sum of squared Frobenius commutator norms of A.
-/

namespace QInteraction
open Matrix Finset Complex
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι : Type} [Fintype ι]
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def line (Y : Sq n) := ∀ B : Sq n, Y*B*Y=(B*Y).trace • Y
def moment (X : ι → Sq n) (w : ι → ℂ) :=
  ∀ B C : Sq n, (∑ p, w p * ((B*X p).trace * (C*X p).trace)) =
    B.trace * C.trace + (B*C).trace
def part (A Y : Sq n) := (A*Y).trace • A - A*Y*A
def pair (U V : Sq n) := (U*V).trace + U.trace*V.trace
def val (X : ι → Sq n) (w : ι → ℂ) (A B : Sq n) :=
  ∑ p, w p * pair (part A (X p)) (part B (X p))

lemma slide (A B Y : Sq n) : (A*(B*Y*B)).trace = (B*A*B*Y).trace := by
  rw [← Matrix.mul_assoc,trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]
lemma prodAux (A B Y : Sq n) (r : line Y) :
    (A*Y*A*(B*Y*B)).trace = (A*B*Y).trace * (B*A*Y).trace := by
  have e : A*Y*A*(B*Y*B) = (A*(Y*(A*B)*Y))*B := by simp only [Matrix.mul_assoc]
  rw [e,r,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (A*Y) B,
    ← Matrix.mul_assoc]
lemma diagAux (A Y : Sq n) :
    (part A Y).trace = (A*Y).trace * A.trace - (A*A*Y).trace := by
  rw [part,trace_sub,trace_smul,smul_eq_mul,trace_mul_comm _ A,← Matrix.mul_assoc]
lemma multAux (A B Y : Sq n) (r : line Y) :
    pair (part A Y) (part B Y) =
     (A*B).trace * ((A*Y).trace * (B*Y).trace)
       - (A*Y).trace * (B*A*B*Y).trace - (B*Y).trace * (A*B*A*Y).trace
       + (A*B*Y).trace * (B*A*Y).trace
       + (A.trace * B.trace) * ((A*Y).trace * (B*Y).trace)
       - A.trace * ((A*Y).trace * (B*B*Y).trace)
       - B.trace * ((A*A*Y).trace * (B*Y).trace)
       + (A*A*Y).trace * (B*B*Y).trace := by
  rw [pair,diagAux,diagAux,part,part,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub]
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    prodAux A B Y r,slide,trace_mul_comm (A*Y*A) B]
  ring

variable {X : ι → Sq n} {w : ι → ℂ}
lemma bilinear (d : moment X w) (r : ∀ p, line (X p)) (A B : Sq n)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    val X w A B = QUniform.normC A B + 2*(A*B).trace^2 +
      2*(A.trace*B.trace*(A*B).trace - A.trace*(A*(B*B)).trace - B.trace*(A*A*B).trace)
       + (A.trace^2-(A*A).trace)*(B.trace^2-(B*B).trace) := by
  have s (c : ℂ) (U V : Sq n) :
      (∑ p, w p * (c * ((U*X p).trace * (V*X p).trace))) =
        c * (U.trace * V.trace + (U*V).trace) := by
    rw [← d, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have t : (A*B*(B*A)).trace=(A*A*(B*B)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have u : (B*(A*B*A)).trace=(A*(B*A*B)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have v : (B*A*B).trace=(A*(B*B)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm B,Matrix.mul_assoc]
  have z : (A*B*A).trace=(A*A*B).trace := by
    rw [trace_mul_comm _ A,← Matrix.mul_assoc]
  simp only [val,fun p => multAux A B (X p) (r p),mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  rw [s,d,d,d,s,s,s,d,t,u,v,z,trace_mul_comm B A,QUniform.cost A B ha hb]
  ring

lemma val_flip (A B : Sq n) : val X w A B = val X w B A := by
  refine sum_congr rfl fun p _ => ?_
  rw [pair,pair,trace_mul_comm,mul_comm (part A (X p)).trace]

lemma unit_cost (A : Sq n) :
    QUniform.normC A (1:Sq n) = 0 := by simp [QUniform.normC]

lemma mixed (d : moment X w) (r : ∀ p, line (X p)) (A : Sq n) (h : A.IsHermitian)
    (t : A.trace=0) (g : (A*A).trace=1) :
    val X w A 1 = -(n:ℂ)*(n+1) := by
  rw [bilinear d r A 1 h isHermitian_one,unit_cost]
  simp [t,g]
  ring
lemma unit_val (d : moment X w) (r : ∀ p, line (X p)) :
    val X w (1:Sq n) 1 = (n:ℂ)^2 * (n^2-1) := by
  rw [bilinear d r _ _ isHermitian_one isHermitian_one,unit_cost]
  simp
  ring

variable {m : ℕ}
def K (A : Fin m → Sq n) (Y : Sq n) :=
  part 1 Y + (n:ℂ) • ∑ i, part (A i) Y

lemma addl (U V W : Sq n) :
    pair (U+V) W = pair U W + pair V W := by
  simp only [pair,trace_add,add_mul]
  ring
lemma addr (U V W : Sq n) :
    pair U (V+W) = pair U V + pair U W := by
  simp only [pair,trace_add,mul_add]
  ring
lemma scalel (c : ℂ) (U V : Sq n) : pair (c • U) V = c * pair U V := by
  simp only [pair,Matrix.smul_mul,trace_smul,smul_eq_mul]; ring
lemma scaler (c : ℂ) (U V : Sq n) : pair U (c • V) = c * pair U V := by
  simp only [pair,Matrix.mul_smul,trace_smul,smul_eq_mul]; ring
lemma suml (U : Fin m → Sq n) (V : Sq n) : pair (∑ i, U i) V = ∑ i, pair (U i) V := by
  simp only [pair,trace_sum,Finset.sum_mul,sum_add_distrib]
lemma sumr (U : Sq n) (V : Fin m → Sq n) : pair U (∑ i, V i) = ∑ i, pair U (V i) := by
  simp only [pair,trace_sum,Finset.mul_sum,sum_add_distrib]

lemma spread (A : Fin m → Sq n) :
    (∑ p, w p * pair (K A (X p)) (K A (X p))) =
      val X w 1 1 + (n:ℂ) * (∑ i, val X w (A i) 1) +
      (n:ℂ) * (∑ j, val X w 1 (A j)) +
      (n:ℂ)^2 * ∑ i, ∑ j, val X w (A i) (A j) := by
  have ex (Y : Sq n) : pair (K A Y) (K A Y) =
      pair (part 1 Y) (part 1 Y) + (n:ℂ) * (∑ i, pair (part (A i) Y) (part 1 Y)) +
      (n:ℂ) * (∑ j, pair (part 1 Y) (part (A j) Y)) +
      (n:ℂ)^2 * ∑ i, ∑ j, pair (part (A i) Y) (part (A j) Y) := by
    rw [K,addl,addr,addr,scaler,scalel,scalel,scaler,sumr,suml,suml]
    simp only [sumr]
    ring
  have lin (c : ℂ) (f : ι → ℂ) :
      (∑ p, w p * (c * f p)) = c * ∑ p, w p * f p := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have flip (f : ι → Fin m → ℂ) :
      (∑ p, w p * ∑ i, f p i) = ∑ i, ∑ p, w p * f p i := by
    simp_rw [mul_sum]; rw [sum_comm]
  simp only [ex,mul_add,sum_add_distrib]
  rw [lin,lin,lin,flip,flip,flip]
  simp only [flip,val]

end
end QInteraction

open QInteraction Matrix Finset in
theorem qubit_commutator_projector_second_moment {n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i, (A i).IsHermitian) (t : ∀ i, (A i).trace=0)
    (g : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    {ι : Type} [Fintype ι] (X : ι → Matrix (Fin n) (Fin n) ℂ) (w : ι → ℂ)
    (d : moment X w) (r : ∀ p, line (X p)) :
    (∑ p, w p * pair (K A (X p)) (K A (X p))) =
      (n:ℂ)^2 * ∑ i, ∑ j, QUniform.normC (A i) (A j) := by
  have v (i : Fin (n-1)) := mixed d r (A i) (h i) (t i) (by simp [g])
  have u (i : Fin (n-1)) : val X w 1 (A i) = -(n:ℂ)*(n+1) := (val_flip _ _).trans (v i)
  have p (i j : Fin (n-1)) : val X w (A i) (A j) =
      QUniform.normC (A i) (A j) + (if i=j then 2 else 0) + 1 := by
    rw [bilinear d r _ _ (h i) (h j)]
    by_cases eq : i=j <;> simp [g,t,eq]
  rw [spread, unit_val d r]
  simp [u,v,p,sum_add_distrib,Finset.sum_ite_eq,Nat.cast_sub hn]
  ring
