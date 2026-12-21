import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.G

/-!
# flat_observable_signed_divisibility

Topic: quantum   Node: f08729a9325f

Provenance: helper lemma. OP-4066. Integrality for pairwise signed commutation in preparation for the sign matrix obstruction.

Let r and m be natural numbers. Let A be m traceless complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². If r is at least two, m is positive and each pair of matrices commutes or anticommutes, then r+1 divides m.
-/

open scoped Matrix
open Matrix Finset
namespace FlatSigns
open QUniform
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def sign (A : Fam r m) (i j : Fin m) : ℂ := by
  classical
  exact if A i * A j = A j * A i then 1 else -1

lemma sd (A : Fam r m) (i : Fin m) : sign A i i = 1 := by simp [sign]
lemma ss (A : Fam r m) (i j : Fin m) : sign A i j = sign A j i := by
  simp only [sign,eq_comm (a := A j * A i)]

lemma law (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (i j : Fin m) : A i * A j = sign A i j • (A j * A i) := by
  unfold sign
  split_ifs with g
  · rw [one_smul,g]
  · rw [neg_smul,one_smul,(hb i j).resolve_left g]

lemma square (hr : 2 ≤ r) (p : 0 < c) (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) (i : Fin m) :
    A i * A i = (r:ℂ)⁻¹ • (1:Mat r) := by
  let Z := A i*A i
  have sc (j : Fin m) : A j * Z = Z * A j := by
    unfold Z
    rw [← Matrix.mul_assoc]
    rcases hb j i with q|q
    · rw [q,Matrix.mul_assoc,q,Matrix.mul_assoc]
    · rw [q,Matrix.neg_mul,Matrix.mul_assoc,q,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  have e : avg A Z = ((c:ℂ)*(r+1)) • Z := by
    simp only [avg,sc,Matrix.mul_assoc,← Matrix.mul_sum]
    rw [size h ht,Matrix.mul_smul,Matrix.mul_one]
  have a := channel h Z
  have tz : Z.trace=1 := by simp [Z,hg]
  have he : ((c:ℂ)*r) • Z + part A Z = (c:ℂ) • (1:Mat r) := by
    rw [e,tz,one_smul,smul_add,mul_add,mul_one,add_smul] at a
    rw [add_right_comm] at a
    exact add_right_cancel (a.trans (add_comm _ _))
  have hi : part A (1:Mat r) = 0 := by simp [part,ht]
  have zp : part A Z = 0 := by
    have ez := congrArg (part A) he
    rw [FlatAction.part_add,FlatAction.part_scale,FlatAction.part_proj hg,
      FlatAction.part_scale,hi,smul_zero] at ez
    have ep : ((c:ℂ)*r+1) • part A Z = 0 := by rw [add_smul,one_smul,ez]
    have hp : (c:ℂ)*r+1 ≠ 0 := by exact_mod_cast (show c*r+1≠0 by positivity)
    exact (smul_eq_zero.mp ep).resolve_left hp
  rw [zp,add_zero,mul_smul] at he
  have g := smul_right_injective (Mat r) (show (c:ℂ) ≠ 0 by exact_mod_cast p.ne') he
  rw [← g,inv_smul_smul₀ (show (r:ℂ) ≠ 0 by exact_mod_cast (show r ≠ 0 by omega))]

lemma rows (hr : 2 ≤ r) (p : 0 < c) (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) (i : Fin m) :
    ∑ j, sign A i j = (r:ℂ)*(c-1) := by
  have e (j : Fin m) : A j * A i * A j = sign A i j • ((r:ℂ)⁻¹ • A i) := by
    rw [law hb j i,ss A j i,Matrix.smul_mul,Matrix.mul_assoc,square hr p h ht hg hb,
      Matrix.mul_smul,Matrix.mul_one]
  have hx := QUniform.diff h ht hg i
  simp only [avg,e,← sum_smul,← mul_smul] at hx
  have hz : A i ≠ 0 := by
    intro v
    have z := hg i i
    simp [v] at z
  rw [← Finset.sum_mul] at hx
  have u : (∑ j, sign A i j)*(r:ℂ)⁻¹ = (c:ℂ)-1 := smul_left_injective ℂ hz hx
  rw [← u,mul_left_comm,mul_inv_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast
    (show r ≠ 0 by omega)),mul_one]

lemma integral (hr : 2 ≤ r) (hm : 1 ≤ m) (p : 0 < c) (h : flat A c)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) : r+1 ∣ m := by
  let i : Fin m := ⟨0,hm⟩
  classical
  let f := fun j => if A i * A j = A j * A i then (1:ℤ) else -1
  have row : ((∑ j, f j : ℤ):ℂ)=(r:ℂ)*(c-1) := by
    simpa [sign,f] using rows hr p h ht hg hb i
  have g : ((∑ j, f j : ℤ):ℝ)=(r:ℝ)*(c-1) := by exact_mod_cast row
  have e : (m:ℝ)=(r+1)*(((∑ j, f j : ℤ):ℝ)+r) := by
    rw [scale h ht hg,g]
    ring
  have a : (m:ℤ)=((r:ℤ)+1)*((∑ j, f j : ℤ)+r) := by exact_mod_cast e
  have b : (↑(r+1):ℤ) ∣ (m:ℤ) := ⟨_,by push_cast;exact a⟩
  exact_mod_cast b
end
end FlatSigns

theorem flat_observable_signed_divisibility {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    r+1 ∣ m := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  exact FlatSigns.integral hr hm hc h ht hg hs
