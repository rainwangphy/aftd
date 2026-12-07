import AFTD.Prelude
import AFTD.Kb.Tcs.OseHomogeneousMonoidDistortionFiniteCover
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion

/-!
# ose_normed_space_finite_one_strong_cover_isometric

Topic: algorithms   Node: 22ebab2ca584

Provenance: helper lemma. Monochromatic homothetic copies for finite colorings of an additive commutative monoid, mathlib Combinatorics.exists_mono_homothetic_copy. Finite determination of Hilbert distortion: arXiv:1602.08426, Lemma 2.9(I). Application to OP-1304.

Every real normed vector space X covered by k indexed one-strongly Euclidean subsets satisfies EmbedsIntoHilbertWithDistortion X 1, for any natural k.
-/

theorem ose_normed_space_finite_one_strong_cover_isometric.{u} (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) (U : Fin k → Set X)
    (hcov : (⋃ i,U i)=Set.univ) (hU : ∀ i,IsOneStronglyEuclidean (U i)) :
    EmbedsIntoHilbertWithDistortion X 1 := by
  refine ose_homogeneous_monoid_distortion_finite_cover X ?_ k U hcov 1 zero_le_one ?_
  · intro n x y b
    simp only [dist_add_right,←Nat.cast_smul_eq_nsmul ℝ,dist_smul₀,Real.norm_natCast]
  · intro i
    obtain ⟨H,M,I,C,F,hF⟩ := hU i 0
    let g (x : U i) : (U i ∪ {0} : Set X) := ⟨x.val,Or.inl x.property⟩
    refine ⟨H,M,I,C,fun x => F (g x),fun x y => ?_⟩
    rw [hF.dist_eq,one_mul]; exact ⟨le_rfl,le_rfl⟩
