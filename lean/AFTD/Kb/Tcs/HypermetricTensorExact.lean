import AFTD.Prelude

/-!
# hypermetric_tensor_exact

Topic: combinatorics   Node: 5f9badaec454

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

For a symmetric form H strictly negative on nonzero arrays with column sums zero, let the Gram blocks of U,V be J−I, J and J+I with J all ones and let the columns of each V have sums given by the corresponding coordinate vector. Equality in the projection inequality implies that w plus its U pairings times U equals its V pairings times V.
-/

open Matrix Finset in
theorem hypermetric_tensor_exact {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (H : Matrix (I × J) (I × J) ℝ) (sym : Hᵀ = H)
    (neg : ∀ w : I × J → ℝ, (∀ j, ∑ i, w (i,j) = 0) → 0 ≤ w ⬝ᵥ H *ᵥ w → w = 0)
    (U : I → I × J → ℝ) (V : J → I × J → ℝ)
    (mass : ∀ j l, (∑ i, V j (i,l)) = if l = j then 1 else 0)
    (uu : ∀ i k, U i ⬝ᵥ H *ᵥ U k = 1 - if i = k then 1 else 0)
    (uv : ∀ i j, U i ⬝ᵥ H *ᵥ V j = 1)
    (vv : ∀ j l, V j ⬝ᵥ H *ᵥ V l = 1 + if j = l then 1 else 0)
    (w : I × J → ℝ)
    (eq : w ⬝ᵥ H *ᵥ w + ∑ i, (U i ⬝ᵥ H *ᵥ w)^2 = ∑ j, (V j ⬝ᵥ H *ᵥ w)^2) :
    w + ∑ i, (U i ⬝ᵥ H *ᵥ w) • U i = ∑ j, (V j ⬝ᵥ H *ᵥ w) • V j := by
  let a := fun i => U i ⬝ᵥ H *ᵥ w
  let b := fun j => V j ⬝ᵥ H *ᵥ w
  let y := w + ∑ i, a i • U i
  let c := fun j => ∑ i, y (i,j)
  let z := y - ∑ j, c j • V j
  have hz (l) : ∑ i, z (i,l) = 0 := by
    simp only [z,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib]
    rw [sum_comm (s := univ (α:=I)) (t:=univ (α:=J))]
    simp [← mul_sum,mass,c]
  have flip (x y : I × J → ℝ) : x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,dotProduct_comm]
  have f (x) : x ⬝ᵥ H *ᵥ z =
      x ⬝ᵥ H *ᵥ w + (∑ i, a i * (x ⬝ᵥ H *ᵥ U i)) - ∑ j, c j * (x ⬝ᵥ H *ᵥ V j) := by
    simp only [z,y,mulVec_sub, mulVec_add,mulVec_sum,mulVec_smul,dotProduct_sub,
      dotProduct_add,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  let d := (∑ i, a i) - ∑ j, c j
  have fu (i) : U i ⬝ᵥ H *ᵥ z = d := by
    rw [f]
    simp only [uu,uv,mul_sub,mul_one,sum_sub_distrib]
    simp [mul_ite,a,d]
  have fv (j) : V j ⬝ᵥ H *ᵥ z = b j + d - c j := by
    rw [f]
    simp only [fun i => flip (V j) (U i),uv,vv,mul_add,mul_one,sum_add_distrib]
    simp [mul_ite,b,d]
    ring
  have e : z ⬝ᵥ H *ᵥ z =
      w ⬝ᵥ H *ᵥ w + ∑ i, (a i)^2 - (∑ j, (b j)^2) + d^2 + ∑ j, (b j-c j)^2 := by
    have id (j) : c j * b j + c j * (b j + d - c j) =
        (b j)^2 + c j * d - (b j-c j)^2 := by ring
    calc
      _ = w ⬝ᵥ H *ᵥ z + (∑ i, a i * (U i ⬝ᵥ H *ᵥ z)) -
          ∑ j, c j * (V j ⬝ᵥ H *ᵥ z) := by
        rw [f z,flip z w]
        simp only [fun i => flip z (U i),fun j => flip z (V j)]
      _ = (w ⬝ᵥ H *ᵥ w + ∑ i, (a i)^2) + (∑ i, a i)*d -
          ∑ j, (c j * b j + c j * (b j + d - c j)) := by
        rw [f w]
        simp only [fun i => flip w (U i), fun j => flip w (V j), fu,fv,sum_add_distrib,
          ← sum_mul, sq]
        unfold a b
        ring
      _ = _ := by
        simp only [id, sum_sub_distrib, sum_add_distrib,← sum_mul]
        unfold d
        ring
  have aux := sum_nonneg (s := univ) fun j _ => sq_nonneg (b j-c j)
  change w ⬝ᵥ H *ᵥ w + ∑ i, (a i)^2 = ∑ j, (b j)^2 at eq
  have zz : z = 0 := neg z hz (by linarith only [e,eq,aux,sq_nonneg d])
  have low : z ⬝ᵥ H *ᵥ z = 0 := by rw [zz]; simp
  have same : b = c := by
    ext j
    have hi : (b j - c j)^2 ≤ ∑ k, (b k - c k)^2 :=
      single_le_sum (f := fun k => (b k - c k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith only [hi,low,e,eq,sq_nonneg d]
  change y = ∑ j, b j • V j
  rw [same]
  exact sub_eq_zero.mp zz
