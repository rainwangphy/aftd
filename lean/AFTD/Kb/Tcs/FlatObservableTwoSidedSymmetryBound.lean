import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableThroughSix
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_two_sided_symmetry_bound

Topic: quantum   Node: 5733ce1c6a59

Provenance: original. Related work: OP-4066. Compare arXiv:2610.36076, Theorem 2 and Section 3.3. That paper treats subsets of the Pauli basis and a discrete update rule, and explicitly leaves continuous symmetries for future work. Here the observables can be arbitrary trace-orthonormal traceless Hermitian matrices. Numerical checks 70779 and 70792.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r is at least 2 and m at least 1. Let X and Y be traceless complex r by r matrices, at least one nonzero. Assume that for each i there is a complex scalar a such that A i times X plus Y times A i minus a times the identity belongs to the complex linear span of the matrices A j. Then r(r+1) ≤ 2(m+r+1) and r(r+1)² ≤ (m+r+1)².
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatAction
open QUniform
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma broad {x y p q u v w : ℝ}
    (hr : 0 < (r:ℝ)) (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hxy : 0 < x+y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 = (r-2*(c*r+1))*(c*r*(x+y)+(p+q)) + c*r*u + (r-c*r+1)*v+r*w) :
    (r:ℝ) ≤ 2*(c*r+1) := by
  by_contra! h
  have ht : 0 < (r:ℝ)-2*(c*r+1) := by linarith
  have ha : 0 < (r:ℝ)-c*r+1 := by linarith
  exact (ne_of_lt (show (0:ℝ) < (r-2*(c*r+1))*(c*r*(x+y)+(p+q)) +
    c*r*u+(r-c*r+1)*v+r*w by positivity)) he

lemma lower (hr : 0 < (r:ℝ)) (hc : 0 < c)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (X Y : Mat r) (hx : X.trace=0) (hy : Y.trace=0) (hne : X ≠ 0 ∨ Y ≠ 0)
    (hxy : ∀ i, ∃ a : ℂ, A i * X + Y * A i - a • (1 : Mat r) ∈ Submodule.span ℂ (Set.range A)) :
    r*(r+1) ≤ 2*(m+r+1) := by
  have e := balance h ha ht hg X Y hx hy
  have z (i : Fin m) : (r:ℝ)*(energy (A i * X+Y*A i) - energy (part A (A i * X+Y*A i))) -
      Complex.normSq (A i * X + Y * A i).trace = 0 := by
    obtain ⟨a,ea⟩ := hxy i
    exact scalar ha ht hg ea
  rw [sum_eq_zero (fun i _ => z i)] at e
  have hp : 0 < energy X + energy Y := by
    rcases hne with hne|hne
    · exact add_pos_of_pos_of_nonneg (en hne) (ep _)
    · exact add_pos_of_nonneg_of_pos (ep _) (en hne)
  have hc' := broad hr hc (ep _) (ep _) hp (ep _) (ep _)
    (sum_nonneg (fun _ _ => ep _)) e
  have eh : (r:ℝ)*(r+1) ≤ 2*(m+r+1) := by
    rw [scale h ht hg]
    linear_combination (r+1)*hc'
  exact_mod_cast eh
end
end FlatAction

theorem flat_observable_two_sided_symmetry_bound {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (X Y : Matrix (Fin r) (Fin r) ℂ) (hx : X.trace = 0) (hy : Y.trace = 0)
    (hne : X ≠ 0 ∨ Y ≠ 0)
    (hxy : ∀ i, ∃ a : ℂ,
      A i * X + Y * A i - a • (1 : Matrix (Fin r) (Fin r) ℂ) ∈ Submodule.span ℂ (Set.range A)) :
    r*(r+1) ≤ 2*(m+r+1) ∧ r*(r+1)^2 ≤ (m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have a := FlatAction.lower rp hc h ha ht hg X Y hx hy hne hxy
  refine ⟨a,?_⟩
  by_cases e : r ≤ 6
  · exact flat_observable_through_six hr e hm A c hc ha ht hg hf
  have b : 4*r ≤ r^2 := by nlinarith
  have t := Nat.mul_le_mul b (le_refl ((r+1)^2))
  have d := Nat.pow_le_pow_left a 2
  nlinarith only [t,d]
