import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraNegative

/-!
# op3583_volterra_gram

Topic: combinatorics   Node: af532a4c5a78

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

For a Gram matrix M and times uᵢ≥0, suppose the vector with entries wᵢG(uᵢ) lies in the null space of M. The quadratic form on w of the entrywise product of M with the Volterra kernel in op3583_volterra_negative is nonpositive.
-/

open Polynomial Finset in
theorem op3583_volterra_gram {ι : Type} [Fintype ι] (G a : ℝ → ℝ)
    (J Z : ℝ → ℝ → ℝ) (h : PowerSweep.Data G a J Z)
    (w u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (M : ι → ι → ℝ)
    (gram : ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i j, M i j = ∑ l, A l i*A l j)
    (mom : ∀ j, ∑ i, w i*G (u i)*M i j=0) :
    (∑ i, ∑ j, w i*w j*M i j*(1+PowerSweep.ker J (u i) (u j))) ≤ 0 := by
  classical
  obtain ⟨n,A,hA⟩ := gram
  let v := fun l i => w i*A l i
  have swap (T : ι → ι → ℝ) :
      (∑ i, ∑ j, w i*w j*M i j*T i j) =
      ∑ l, ∑ i, ∑ j, v l i*v l j*T i j := by
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    apply sum_congr rfl
    intro j _
    rw [hA,mul_sum,sum_mul]
    apply sum_congr rfl
    intro l _
    unfold v
    ring
  let b := fun l => ∑ i, v l i*G (u i)
  have zero : ∑ l, (b l)^2 = 0 := by
    trans ∑ l, ∑ i, ∑ j, v l i*v l j*(G (u i)*G (u j))
    · apply sum_congr rfl
      intro l _
      unfold b
      rw [sq,sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [←swap (fun i j => G (u i)*G (u j)),sum_comm]
    apply sum_eq_zero
    intro j _
    trans (∑ i, w i*G (u i)*M i j)*(w j*G (u j))
    · rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [mom,zero_mul]
  rw [swap]
  apply sum_nonpos
  intro l hl
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (b k))).mp zero l hl
  exact op3583_volterra_negative G a J Z h (v l) u hu (sq_eq_zero_iff.mp z)
