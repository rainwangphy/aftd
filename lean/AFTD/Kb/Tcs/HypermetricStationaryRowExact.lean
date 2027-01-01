import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricTensorStrict
import AFTD.Kb.Tcs.HypermetricTensorExact

/-!
# hypermetric_stationary_row_exact

Topic: combinatorics   Node: 81fcd8030dcf

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

Under the three stationary Gram identities with strictly conditionally negative A and positive definite C, equality in the row contraction at a hollow index i forces yⱼ = Xᵢⱼ(Cy)ⱼ Lᵢⱼ, where X = AL.
-/

open Matrix Finset in
theorem hypermetric_stationary_row_exact {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ) (L : Matrix I J ℝ)
    (sym : Aᵀ = A)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ≠ 0 → u ⬝ᵥ A *ᵥ u < 0)
    (hc : C.PosDef)
    (mass : ∀ j, ∑ i, L i j = 1)
    (p : ∀ i k, A i k * (L i ⬝ᵥ C *ᵥ L k) = 1 - if i = k then 1 else 0)
    (q : ∀ j l, (Lᵀ j ⬝ᵥ A *ᵥ Lᵀ l) * C j l = 1 + if j = l then 1 else 0)
    (r : ∀ i j, (A i ⬝ᵥ Lᵀ j) * (L i ⬝ᵥ C j) = 1)
    (i : I) (aa : A i i = 0) (y : J → ℝ)
    (eq : (∑ k, (A i k * (L k ⬝ᵥ C *ᵥ y))^2) =
          ∑ j, ((A i ⬝ᵥ Lᵀ j) * (C j ⬝ᵥ y))^2) :
    ∀ j, y j = ((A i ⬝ᵥ Lᵀ j) * (C j ⬝ᵥ y)) * L i j := by
  let H : Matrix (I × J) (I × J) ℝ := of fun p q => A p.1 q.1 * C p.2 q.2
  let tens := fun (a : I → ℝ) (b : J → ℝ) (p : I × J) => a p.1 * b p.2
  have sc : Cᵀ = C := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hc.isHermitian
  have hsym : Hᵀ = H := by
    ext i j
    change A j.1 i.1 * C j.2 i.2 = A i.1 j.1 * C i.2 j.2
    rw [← transpose_apply A,← transpose_apply C,sym,sc]
  have pair (a b c d) :
      tens a b ⬝ᵥ H *ᵥ tens c d = (a ⬝ᵥ A *ᵥ c) * (b ⬝ᵥ C *ᵥ d) := by
    have act : H *ᵥ tens c d = tens (A *ᵥ c) (C *ᵥ d) := by
      ext u
      simp only [H,tens,mulVec,dotProduct,of_apply,Fintype.sum_prod_type]
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [act]
    simp only [tens,dotProduct,Fintype.sum_prod_type]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  let U := fun i => tens (Pi.single i 1) (L i)
  let V := fun j => tens (Lᵀ j) (Pi.single j 1)
  have singleI (i) (v : I → ℝ) : Pi.single i 1 ⬝ᵥ v = v i := by simp
  have singleJ (j) (v : J → ℝ) : Pi.single j 1 ⬝ᵥ v = v j := by simp
  have vcol (j) : C *ᵥ Pi.single j 1 = C j := by
    rw [mulVec_single_one]
    exact congrFun sc j
  have tv (j l) : (∑ i, V j (i,l)) = if l = j then 1 else 0 := by
    by_cases h : l = j <;> simp [V,tens,Pi.single_apply,h,mass]
  have uu (i k) : U i ⬝ᵥ H *ᵥ U k = 1 - if i = k then 1 else 0 := by
    unfold U
    rw [pair,singleI,mulVec_single_one]
    exact p i k
  have uv (i j) : U i ⬝ᵥ H *ᵥ V j = 1 := by
    unfold U V
    rw [pair,singleI,vcol]
    exact r i j
  have vv (j l) : V j ⬝ᵥ H *ᵥ V l = 1 + if j = l then 1 else 0 := by
    unfold V
    rw [pair,singleJ,mulVec_single_one]
    exact q j l
  have neg (w : I × J → ℝ) (hw : ∀ j, ∑ i, w (i,j) = 0) : 0 ≤ w ⬝ᵥ H *ᵥ w → w = 0 :=
    hypermetric_tensor_strict A C ha hc w hw
  let w := tens (Pi.single i 1) y
  have aw : w ⬝ᵥ H *ᵥ w = 0 := by
    unfold w
    rw [pair,singleI,mulVec_single_one]
    change A i i * _ = _
    rw [aa,zero_mul]
  have au (k) : U k ⬝ᵥ H *ᵥ w = A i k * (L k ⬝ᵥ C *ᵥ y) := by
    unfold U w
    rw [pair,singleI,mulVec_single_one]
    change Aᵀ i k * _ = _
    rw [sym]
  have av (j) : V j ⬝ᵥ H *ᵥ w = (A i ⬝ᵥ Lᵀ j) * (C j ⬝ᵥ y) := by
    unfold V w
    rw [pair,singleJ,mulVec_single_one,dotProduct_comm]
    change (Aᵀ i ⬝ᵥ Lᵀ j) * (C j ⬝ᵥ y) = _
    rw [sym]
  have e := hypermetric_tensor_exact H hsym neg U V tv uu uv vv w (by
    simp only [aw,zero_add,au,av]; exact eq)
  intro j
  simp only [au,av] at e
  have out := congrFun e (i,j)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w,U,V,tens,
    Pi.single_apply,Matrix.transpose_apply, mul_ite, mul_one, mul_zero] at out
  simpa [aa] using out
