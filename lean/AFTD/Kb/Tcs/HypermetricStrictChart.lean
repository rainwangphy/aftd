import AFTD.Prelude

/-!
# hypermetric_strict_chart

Topic: combinatorics   Node: 40c628acda42

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Step in the two-location reduction of hypermetric_stationary_coordinates.

Let A be real symmetric on a finite set, strictly negative on nonzero zero-sum vectors. Suppose p has sum one, a=Ap is entrywise positive and r=aᵀp>0. Then r zᵀAz≤(aᵀz)² for every z and the matrix with entries r Aᵢₖ/(aᵢaₖ) is strictly negative on nonzero zero-sum vectors.
-/

open Finset in
theorem hypermetric_strict_chart {I : Type*} [Fintype I]
    (A : I → I → ℝ) (p a : I → ℝ) (r : ℝ)
    (asym : ∀ i k, A i k = A k i)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (mass : ∑ i, p i = 1)
    (mix : ∀ i, ∑ k, A i k * p k = a i)
    (value : ∑ i, a i * p i = r)
    (ha : ∀ i, 0 < a i) (hr : 0 < r) :
    (∀ z : I → ℝ, r * (∑ i, ∑ k, z i * z k * A i k) ≤ (∑ i, a i * z i)^2) ∧
    (∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * (r * A i k / (a i * a k))) < 0) := by
  let Q (z : I → ℝ) := ∑ i, ∑ k, z i * z k * A i k
  let f (z : I → ℝ) := ∑ i, a i * z i
  have pair (z : I → ℝ) : (∑ i, ∑ k, z i * p k * A i k) = f z := by
    refine sum_congr rfl fun i _ => ?_
    rw [← mix i,sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have sub (z : I → ℝ) (t : ℝ) :
      Q (fun i => z i - t * p i) = Q z - 2 * t * f z + t^2*r := by
    have cross : (∑ i, ∑ k, p i * z k * A i k) = f z := by
      rw [sum_comm,← pair z]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [asym i k]; ring
    have pp : (∑ i, ∑ k, p i * p k * A i k) = r := (pair p).trans value
    rw [show 2*t*f z = t*f z + t*f z by ring]
    have sum : t*f z + t*f z =
        t * (∑ i, ∑ k, z i * p k * A i k) + t * (∑ i, ∑ k, p i * z k * A i k) := by
      rw [cross,pair]
    rw [sum,← pp]
    unfold Q
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have orth (z : I → ℝ) (hz : z ≠ 0) (eq : f z = 0) : Q z < 0 := by
    let t := ∑ i, z i
    let v := fun i => z i - t * p i
    have tot : ∑ i, v i = 0 := by
      unfold v
      rw [sum_sub_distrib,← mul_sum,mass,mul_one]
      exact sub_self _
    have id : Q v = Q z + t^2*r := by rw [show Q v = _ from sub z t,eq]; ring
    by_cases e : t = 0
    · have pos := neg z hz e
      exact pos
    have nonpos : Q v ≤ 0 := by
      by_cases h : v = 0
      · simp [Q,h]
      exact (neg v h tot).le
    have hp := mul_pos (sq_pos_of_ne_zero e) hr
    linarith only [id,nonpos,hp]
  constructor
  · intro z
    let t := f z / r
    let v := fun i => z i - t * p i
    have val : t*r = f z := div_mul_cancel₀ _ hr.ne'
    have eq : f v = 0 := by
      calc
        _ = f z - t * (∑ i, a i * p i) := by
          unfold f v
          simp only [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [value,val,sub_self]
    have bound : Q v ≤ 0 := by
      by_cases h : v = 0
      · simp [Q,h]
      exact (orth v h eq).le
    have id : Q v = Q z - 2*t*f z + t^2*r := sub z t
    change r * Q z ≤ (f z)^2
    rw [id,← val] at bound
    rw [← val]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hr.le bound]
  · intro h hn hh
    let z := fun i => h i / a i
    have nz : z ≠ 0 := by
      intro bad
      apply hn
      funext i
      have e : h i / a i = 0 := congrFun bad i
      exact (div_eq_zero_iff.mp e).resolve_right (ha i).ne'
    have eq : f z = 0 := by
      unfold f z
      rw [← hh]
      refine sum_congr rfl fun i _ => ?_
      field_simp [(ha i).ne']
    calc
      _ = r * Q z := by
        unfold Q z
        simp only [mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        ring
      _ < 0 := mul_neg_of_pos_of_neg hr (orth z nz eq)
