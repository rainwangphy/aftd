import AFTD.Prelude
import AFTD.Kb.Tcs.IsSelfOrthogonalMdsCode
import AFTD.Kb.Tcs.IsMdsCode
import AFTD.Kb.Tcs.SquareWeightRankOneMomentColumn
import AFTD.Kb.Tcs.MdsCodeTwoCoordinateSeparation

/-!
# self_orthogonal_mds_punctured_evaluation_impossible

Topic: information   Node: 8284e433ebc8

Provenance: original. Related work: arXiv:2611.30048 Conjecture 2 (OP-2246)

Let F be a finite field with decidable equality and cardinality q = 2d + 3 for a positive natural number d. Let C be a subspace of functions from Fin (q+1) to F. Label the coordinates by a bijection e from Option F to Fin (q+1). Suppose v is a nowhere zero function from F to F and w is a sequence of vectors indexed by the natural numbers. For each i ≤ d and x in F suppose w(i) at e(some x) equals v(x) times x^i, with no constraint at e(none). If C equals the span over F of the w(i) with i ≤ d, then C is not a self-orthogonal MDS code of length q+1 and dimension d+1.
-/

theorem self_orthogonal_mds_punctured_evaluation_impossible
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 0 < d) (hq : Fintype.card F = 2*d+3)
    (C : Subspace F (Fin (Fintype.card F + 1) → F))
    (e : Option F ≃ Fin (Fintype.card F + 1))
    (v : F → F) (hv : ∀ x, v x ≠ 0)
    (w : ℕ → Fin (Fintype.card F + 1) → F)
    (hw : ∀ i ≤ d, ∀ x : F, w i (e (some x)) = v x * x^i)
    (hspan : Submodule.span F (w '' Set.Iic d) = C) :
    ¬ is_self_orthogonal_mds_code (Fintype.card F + 1) (d+1) C := by
  intro hC
  have hmem (i : ℕ) (hi : i ≤ d) : w i ∈ C := by
    rw [← hspan]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  let a := fun i => w i (e none)
  have h (i : ℕ) (hi : i ≤ d) (j : ℕ) (hj : j ≤ d) :
      a i * a j + ∑ x : F, v x ^ 2 * x ^ (i+j) = 0 := by
    have hm := hC.1 (w i) (hmem i hi) (w j) (hmem j hj)
    rw [← e.sum_comp (fun t => w i t * w j t), Fintype.sum_option] at hm
    refine Eq.trans ?_ hm
    refine congrArg (a i * a j + ·) (Finset.sum_congr rfl ?_)
    intro x _
    rw [hw i hi, hw j hj, pow_add]
    ring
  obtain ⟨t, ht⟩ := square_weight_rank_one_moment_column hq v hv a h
  obtain ⟨u, hu, hu1, hu0⟩ := mds_code_two_coordinate_separation hC.2 (by omega) (by omega)
    (e none) (e (some t)) (e.injective.ne (by simp))
  have bad : u (e none) * v t = a 0 * u (e (some t)) := by
    clear hu1 hu0
    rw [← hspan] at hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      change a i * v t = a 0 * w i (e (some t))
      rw [ht i hi, hw i hi]
      ring
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, mul_add, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * hx
  rw [hu1, hu0, one_mul, mul_zero] at bad
  exact hv t bad
