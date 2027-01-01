import AFTD.Prelude

/-!
# hypermetric_two_level_log_sum

Topic: combinatorics   Node: 688993208b65

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For 0<u≤1/64 take m copies of (2,−1,−1), their opposites and a zero on the other side. The ordered-pair signed marginal log sum with negative diagonals halved equals 2m² times the logarithm of (1−4u)(1−u)⁴(1+2u)⁴ divided inside the logarithm by (1+4u)(1+u)⁴(1−2u)⁴, minus 6m log 2.
-/

open Finset in
theorem hypermetric_two_level_log_sum (m : ℕ) (u : ℝ) (hu : 0 < u) (hs : u ≤ 1/64) :
    let v := fun j : Fin m × Fin 3 => if j.2 = 0 then (2:ℝ) else -1
    let w : Option (Fin m × Fin 3) → ℝ := fun i => i.elim 0 (fun j => -v j)
    let A := fun i k => 1 - u * (w i * w k)
    let B := fun j l => (1 - u * (v j * v l)) / (if j = l then 2 else 1)
    let X := fun i j => 1 - u * (w i * v j)
    (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
      (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) -
      2 * (∑ i, ∑ j, Real.log (X i j)) =
    2 * (m:ℝ)^2 * (Real.log (1-4*u) + 4 * Real.log (1-u) + 4 * Real.log (1+2*u)
      - (Real.log (1+4*u) + 4 * Real.log (1+u) + 4 * Real.log (1-2*u))) -
    6 * (m:ℝ) * Real.log 2 := by
  intro v w A B X
  let L := fun j l => Real.log (1-u*(v j * v l))
  let M := fun j l => Real.log (1+u*(v j * v l))
  have first : (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) =
      (∑ i, ∑ k, Real.log (A i k)) - ∑ i, Real.log (A i i) := by
    have row (i k) : (if i = k then 0 else Real.log (A i k)) =
        Real.log (A i k) - (if i = k then Real.log (A i i) else 0) := by
      by_cases e : i = k <;> simp [e]
    simp_rw [row]
    simp [sum_sub_distrib]
  have neg (j l) : (if j = l then 2 else 1) * Real.log (B j l) =
      L j l + (if j = l then L j j - 2 * Real.log 2 else 0) := by
    by_cases h : j = l
    · subst l
      have pos : 0 < 1-u*(v j * v j) := by
        unfold v
        split <;> linarith
      simp only [B,if_true,L,Real.log_div pos.ne' (by norm_num : (2:ℝ) ≠ 0)]
      ring
    · simp [B,L,h]
  have second : (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) =
      (∑ j, ∑ l, L j l) + ∑ j, L j j - 6 * (m:ℝ) * Real.log 2 := by
    simp_rw [neg]
    simp [sum_add_distrib, sum_sub_distrib]
    ring
  have pos : (∑ i, ∑ k, Real.log (A i k)) = ∑ j, ∑ l, L j l := by
    simp [Fintype.sum_option,A,L,w,Option.elim,sub_eq_add_neg]
  have diag : (∑ i, Real.log (A i i)) = ∑ j, L j j := by
    simp [Fintype.sum_option,A,L,w,Option.elim]
  have cross : (∑ i, ∑ j, Real.log (X i j)) = ∑ j, ∑ l, M j l := by
    simp [Fintype.sum_option,X,M,w,Option.elim]
  rw [first,second,pos,diag,cross]
  have sL : (∑ j, ∑ l, L j l) =
      (m:ℝ)^2*(Real.log (1-4*u) + 4 * Real.log (1-u) + 4 * Real.log (1+2*u)) := by
    have h₂ : (2 : Fin 3) ≠ 0 := by decide
    norm_num [h₂,L,v,Fintype.sum_prod_type,Fin.sum_univ_three,Fin.reduceEq]
    try simp [sum_const]
    ring_nf
  have sM : (∑ j, ∑ l, M j l) =
      (m:ℝ)^2*(Real.log (1+4*u) + 4 * Real.log (1+u) + 4 * Real.log (1-2*u)) := by
    have h₂ : (2 : Fin 3) ≠ 0 := by decide
    norm_num [h₂,M,v,Fintype.sum_prod_type,Fin.sum_univ_three,Fin.reduceEq]
    try simp [sum_const]
    ring_nf
  rw [sL,sM]
  ring
