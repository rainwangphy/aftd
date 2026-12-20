import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTripleEnergy

/-!
# flat_observable_cubic_bound

Topic: quantum   Node: 23a8f3a36da6

Provenance: original. Related work: OP-4066, building on qubit_spherical_commutator_energy and the polarization identity for OP-3544. Theorem 2 of arXiv:2610.36076 treats subsets of the Pauli basis. The incidence bound reviewed in arXiv:1909.07954, Section 1, concerns symplectic polar spaces.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For integers r ≥ 2 and m ≥ 1, r(r+1)² ≤ m² + 3m(r+1), with equality if and only if trace(A k A i A j) vanishes for every triple i,j,k.
-/

open scoped Matrix
open Finset

theorem flat_observable_cubic_bound {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {c : ℝ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2) :
    r*(r+1)^2 ≤ m^2 + 3*m*(r+1) ∧
    (r*(r+1)^2 = m^2 + 3*m*(r+1) ↔ ∀ i j k, (A k * (A i * A j)).trace = 0) := by
  obtain ⟨he,h⟩ := flat_observable_triple_energy A ha ht hg hf
  let i₀ : Fin m := ⟨0,hm⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have es (i : Fin m) :
      (m:ℝ)^2 + 3*m*(r+1) - r*(r+1)^2 =
      r*((r:ℝ)+1)^2 * (∑ j, ∑ k, Complex.normSq (A k * (A i * A j)).trace) := by
    rw [h i,he]
    ring
  have hn (i j : Fin m) : 0 ≤ ∑ k, Complex.normSq (A k * (A i * A j)).trace :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  constructor
  · have l : (r:ℝ)*(r+1)^2 ≤ (m:ℝ)^2 + 3*m*(r+1) := by
      rw [← sub_nonneg,es i₀]
      exact mul_nonneg (by positivity) (sum_nonneg fun j _ => hn i₀ j)
    exact_mod_cast l
  constructor
  · intro e i j k
    have er : (r:ℝ)*(r+1)^2 = (m:ℝ)^2 + 3*m*(r+1) := by exact_mod_cast e
    have t := es i
    rw [← er,sub_self] at t
    have z := (mul_eq_zero.mp t.symm).resolve_left (by positivity)
    have u := (sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp z j (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg _)).mp u k (mem_univ _))
  · intro e
    have v := es i₀
    simp only [e, Complex.normSq_zero,sum_const_zero,mul_zero] at v
    exact_mod_cast (sub_eq_zero.mp v).symm
