import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableBoundOfTightCompression
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# flat_observable_bound_of_visible_compression

Topic: quantum   Node: b83568cf2748

Provenance: helper lemma. OP-4066. Conditional form of the main inequality from the scalar compression bound for projections inside the operator system.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r is at least two and k is a positive integer. Let P be a Hermitian r by r complex matrix with P²=P and trace k. Suppose for each i that P times A i times P equals a times P for some complex scalar a depending on i. If P minus some complex multiple of the identity belongs to the complex span of the A i, then k(m+r+1)=r(r+1) and r(r+1)² ≤ (m+r+1)².
-/

theorem flat_observable_bound_of_visible_compression {r m k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (hv : ∃ b : ℂ, P - b • (1 : Matrix (Fin r) (Fin r) ℂ) ∈ Submodule.span ℂ (Set.range A)) :
    k*(m+r+1) = r*(r+1) ∧ r*(r+1)^2 ≤ (m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  obtain ⟨b,hb⟩ := hv
  have ht0 : QUniform.part A P = P - b • (1 : QUniform.Mat r) := by
    have h0 : QUniform.part A 1 = 0 := by simp [QUniform.part,ht]
    have he := FlatAction.fix hg hb
    rw [FlatAction.part_sub,FlatAction.part_scale,h0,smul_zero,sub_zero] at he
    exact he
  have e : (b:ℂ)*r = k := by
    have et : (QUniform.part A P).trace = 0 := by simp [QUniform.part,Matrix.trace_sum,ht]
    rw [ht0,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,pk,Fintype.card_fin,
      smul_eq_mul] at et
    exact (sub_eq_zero.mp et).symm
  choose a ea using hp
  have v : 1-b=(k:ℂ)*c := by
    have z := (FlatCode.compress hr hk hc h ha ht hg ph pp pk a ea).2.2
    rw [ht0,Matrix.sub_mul,pp,Matrix.smul_mul,Matrix.one_mul] at z
    have e2 := congrArg Matrix.trace z
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,pk,smul_eq_mul,smul_eq_mul] at e2
    apply mul_right_cancel₀ (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne')
    linear_combination e2
  have f : (k:ℝ)*(c*r+1)=r := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination -(r:ℂ)*v - e
  have d : k*(m+r+1)=r*(r+1) := by
    have eq : (k:ℝ)*(m+r+1)=(r:ℝ)*(r+1) := by
      rw [QUniform.scale h ht hg]
      linear_combination ((r:ℝ)+1)*f
    exact_mod_cast eq
  exact ⟨d,flat_observable_bound_of_tight_compression hr hk A c hc ha ht hg hf P ph pp pk (fun i => ⟨a i,ea i⟩) d⟩
