import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.FlatObservableSignMatrixObstruction
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableCubicBound
import AFTD.Kb.Tcs.FlatObservableSquareDivisibleBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_observable_signed_power_bound

Topic: quantum   Node: 8e9afa34df05

Provenance: original. Related work: OP-4066. See arXiv:2610.36076, Theorem 2, for the discrete equivalence and the incidence bound recalled in arXiv:2406.03043, Section 1. That bound permits ten points per generator at binary rank seven. Experiment 70811.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Assume m is positive and r=2^n for a positive integer n with n ≤ 10 or n even. If for each i and j the product A i times A j equals either A j times A i or its negative, then r(r+1)² ≤ (m+r+1)².
-/

open scoped Matrix
open Matrix Finset
namespace FlatSigns
open QUniform
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {r m : ℕ} {A : Fam r m} {c : ℝ}
open scoped Classical
def hits (A : Fam r m) (i j : Fin m) : Prop :=
  i=j ∨ ∃ k, (A k*(A i*A j)).trace ≠ 0

lemma hs (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (i j : Fin m) : hits A i j ↔ hits A j i := by
  simp only [hits,eq_comm (a:=j)]
  rcases hb i j with e|e
  · rw [e]
  · simp [e,Matrix.mul_neg]

lemma tri (hr : 2 ≤ r) (p : 0 < c) (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (i j : Fin m) (ne : i ≠ j) (hit : hits A i j) :
    ∃ k, i≠k ∧ j≠k ∧ hits A i k ∧ hits A j k := by
  obtain ⟨k,e⟩ := hit.resolve_left ne
  have g : (A j * (A k * A i)).trace ≠ 0 := by rwa [trace_mul_cycle'] at e
  have u : (A i * (A j * A k)).trace ≠ 0 := by rwa [trace_mul_cycle'] at g
  refine ⟨k,?_,?_,(hs hb _ _).mp (Or.inr ⟨j,g⟩),Or.inr ⟨i,u⟩⟩
  · rintro rfl
    rw [square hr p h ht hg hb,Matrix.mul_smul,Matrix.mul_one,trace_smul,ht,smul_zero] at g
    contradiction
  · rintro rfl
    rw [square hr p h ht hg hb,Matrix.mul_smul,Matrix.mul_one,trace_smul,ht,smul_zero] at u
    contradiction

lemma second (hr : 2 ≤ r) (p : 0 < c) (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (i j : Fin m) (ne : i ≠ j) (H : Sq (Fin m)) (v : ∀ i j,H i j=sign A i j) :
    (H*H) i j=(r:ℂ)*c - (r:ℂ)*(if hits A i j then 1 else 0) := by
  classical
  let Z := A i*A j
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
  have zn : Z ≠ 0 := by
    intro e
    have a : A i*Z = (r:ℂ)⁻¹ • A j := by
      rw [show Z=A i*A j by rfl,← Matrix.mul_assoc,square hr p h ht hg hb,Matrix.smul_mul,
        Matrix.one_mul]
    rw [e,Matrix.mul_zero] at a
    have q := (smul_eq_zero.mp a.symm).resolve_left (inv_ne_zero rn)
    have z := hg j j
    simp [q] at z
  have s (k : Fin m) : A k*Z*A k = (H i k*H k j) • ((r:ℂ)⁻¹ • Z) := by
    rw [show Z=A i*A j by rfl,v,v,← Matrix.mul_assoc (A k) (A i),
      law hb k i,ss A k i,Matrix.smul_mul,Matrix.mul_assoc (A i),law hb k j,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_assoc (A i),Matrix.mul_assoc (A j),square hr p h ht hg hb,
      Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,← mul_smul]
  have av : avg A Z = ((H*H) i j * (r:ℂ)⁻¹) • Z := by
    rw [avg,Matrix.mul_apply]
    simp_rw [s]
    rw [← sum_smul,← mul_smul]
  have a := channel h Z
  rw [av,show Z.trace=0 by simp [Z,hg,ne],zero_smul,add_zero] at a
  by_cases hit : hits A i j
  · obtain ⟨k,hk⟩ := hit.resolve_left ne
    have e := congrArg (fun M : Mat r => (A k*M).trace) a
    rw [Matrix.mul_add,trace_add,FlatAction.part_coeff hg,Matrix.mul_smul,Matrix.mul_smul,
      trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,← add_one_mul] at e
    have f := mul_right_cancel₀ hk e
    rw [if_pos hit,mul_one]
    rw [← mul_one ((H*H) i j),← inv_mul_cancel₀ rn,← mul_assoc,eq_sub_of_add_eq f]
    ring
  · have z : part A Z = 0 := by
      have f (k : Fin m) : (A k * Z).trace=0 := by
        by_contra w
        exact hit (Or.inr ⟨k,w⟩)
      simp [part,f]
    rw [z,add_zero] at a
    have f : (H*H) i j * (r:ℂ)⁻¹=c := smul_left_injective ℂ zn a
    rw [if_neg hit,mul_zero,sub_zero,← f,mul_left_comm,mul_inv_cancel₀ rn,mul_one]

lemma no128 (hr : 2 ≤ r) (p : 0 < c) (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (er : r=128) (em : m=1290) : False := by
  classical
  let H : Sq (Fin m) := Matrix.of (sign A)
  let R : Sq (Fin m) := Matrix.of fun i j => if hits A i j then 1 else 0
  have cp : (r:ℂ)*c=10 := by
    have g := scale h ht hg
    rw [em,er] at g
    norm_num at g
    exact_mod_cast (show (r:ℝ)*c=10 by rw [er];norm_num;linarith)
  have rc : (r:ℂ)=128 := by exact_mod_cast er
  have rd (i : Fin m) : R i i=1 := by simp [R,hits]
  apply flat_observable_sign_matrix_obstruction (show Fintype.card (Fin m)=1290 by rw [Fintype.card_fin,em]) H R
    (sd A) (ss A) _ _ rd
  · intro i j
    simp only [R,Matrix.of_apply,hs hb i j]
  · intro i j ne h0
    have e : hits A i j := by simpa [R] using h0
    obtain ⟨k,a,b,x,y⟩ := tri hr p h ht hg hb i j ne e
    exact ⟨k,a,b,by simp [R,x],by simp [R,y]⟩
  · intro i j
    by_cases ne : i=j
    · subst j
      have f (k : Fin m) : H i k*H k i=1 := by
        change sign A i k*sign A k i=1
        rw [ss A k i]
        unfold sign
        split_ifs <;> norm_num
      rw [Matrix.mul_apply,if_pos rfl,rd]
      simp [f,em]
      <;> norm_num
    · rw [second hr p h ht hg hb i j ne H (fun _ _ => rfl),cp,rc,if_neg ne]
      simp only [R,Matrix.of_apply]
      ring
  · intro i
    change ∑ j, sign A i j = -118
    rw [rows hr p h ht hg hb,mul_sub,cp,rc]
    norm_num
  · intro i j
    simp only [R,Matrix.of_apply]
    split_ifs <;> simp

lemma reduce_dim {n r m : ℕ} (hr : r=2^n) (hn : n ≤ 10)
    (hd : r+1 ∣ m) (hc : r*(r+1)^2 ≤ m^2+3*m*(r+1))
    (hx : r=128 → m=1290 → False) : r*(r+1)^2 ≤ (m+r+1)^2 := by
  obtain ⟨t,et⟩ := hd
  have h1 : r ≤ t^2+3*t := by
    apply le_of_mul_le_mul_right _ (show 0 < (r+1)^2 by positivity)
    rw [et] at hc
    nlinarith only [hc]
  have h2 : r ≤ (t+1)^2 := by
    subst r
    by_contra! hlt
    have v : t < 32 := by
      have a := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      norm_num at a
      nlinarith
    have gap (a b : ℕ) (up : 2^n < (b+1)^2) (lo : a^2+3*a < 2^n) : a < t ∧ t < b := by
      constructor
      · by_contra! h
        nlinarith
      · by_contra! h
        nlinarith
    interval_cases n
    · norm_num at hlt
      <;> nlinarith
    · have := gap 0 1 (by decide) (by decide)
      omega
    · have := gap 0 2 (by decide) (by decide)
      have m : t=1 := by omega
      norm_num [m] at hlt
    · have := gap 1 2 (by decide) (by decide)
      omega
    · have := gap 2 4 (by decide) (by decide)
      have m : t=3 := by omega
      norm_num [m] at hlt
    · have := gap 4 5 (by decide) (by decide)
      omega
    · have := gap 6 8 (by decide) (by decide)
      have m : t=7 := by omega
      norm_num [m] at hlt
    · have := gap 9 11 (by decide) (by decide)
      exact hx rfl (by rw [et,show t=10 by omega]; decide)
    · have := gap 14 16 (by decide) (by decide)
      have m : t=15 := by omega
      norm_num [m] at hlt
    · have := gap 21 22 (by decide) (by decide)
      omega
    · have := gap 30 32 (by decide) (by decide)
      have m : t=31 := by omega
      norm_num [m] at hlt
  calc
    _ ≤ (t+1)^2*(r+1)^2 := Nat.mul_le_mul_right _ h2
    _ = _ := by rw [et];ring
end
end FlatSigns

theorem flat_observable_signed_power_bound {r m n : ℕ}
    (hr : r = 2^n) (hp : 1 ≤ n) (hn : n ≤ 10 ∨ Even n) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    r*(r+1)^2 ≤ (m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have h2 : 2 ≤ r := by
    rw [hr]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have divi := flat_observable_signed_divisibility h2 hm A c hc ht hg hf hs
  rcases hn with hn | ⟨u,he⟩
  · exact FlatSigns.reduce_dim hr hn divi
      (flat_observable_cubic_bound h2 hm A ha ht hg hf).1 (FlatSigns.no128 h2 hc h ht hg hs)
  · exact flat_observable_square_divisible_bound h2 hm (s:=2^u) (by rw [hr,he,pow_add,sq]) divi A ha ht hg hf
