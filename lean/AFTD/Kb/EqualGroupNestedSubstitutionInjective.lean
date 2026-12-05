import AFTD.Prelude
import AFTD.Kb.PositiveDegreeCompInjective
import AFTD.Kb.TriangularPolynomialSubstitutionInjective
import AFTD.Kb.Tcs.CslibSKIPolynomialEval
import AFTD.Kb.Physics.ACCSystemHomComp

/-!
# equal_group_nested_substitution_injective

Topic: algebra   Node: 66fc32031df1

Provenance: helper lemma. Algebraic reduction for uniform-group contracted suffixes in the one-extra route to arXiv:2612.02091v1, Conjecture 4.4.

For every positive integer s, the two-variable polynomial substitution X ↦ (1+X+Y)^s−(1+Y)^s and Y ↦ (1+Y)^s−1 is injective over the rationals.
-/

namespace EqualGroupNestedSubstitution
noncomputable def hom (s : ℕ) : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    if i = 0 then
      (1 + MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ s -
        (1 + MvPolynomial.X (1 : Fin 2)) ^ s
    else (1 + MvPolynomial.X (1 : Fin 2)) ^ s - 1)
end EqualGroupNestedSubstitution

open MvPolynomial

/-- The coefficient substitution `Y ↦ (1+Y)^s − 1` at the level of `Fin 1`-indexed polynomials. -/
noncomputable def egns_coeffSub (s : ℕ) :
    MvPolynomial (Fin 1) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun _ => (1 + MvPolynomial.X 0) ^ s - 1

/-- The inner polynomial `(1+X)^s − 1` over `MvPolynomial (Fin 0) ℚ`. -/
noncomputable def egns_gInner (s : ℕ) : Polynomial (MvPolynomial (Fin 0) ℚ) :=
  (1 + Polynomial.X) ^ s - 1

/-- The outer polynomial `(X + (1+Y))^s − (1+Y)^s` in `X` over `MvPolynomial (Fin 1) ℚ`. -/
noncomputable def egns_qOuter (s : ℕ) : Polynomial (MvPolynomial (Fin 1) ℚ) :=
  (1 + Polynomial.X + Polynomial.C (MvPolynomial.X 0)) ^ s -
    (1 + Polynomial.C (MvPolynomial.X 0)) ^ s

lemma egns_natDeg (s : ℕ) (hs : 0 < s) {R : Type*}
    [CommRing R] [Nontrivial R] (c : R) :
    0 < (((1 + Polynomial.X + Polynomial.C c) ^ s - (1 + Polynomial.C c) ^ s :
      Polynomial R)).natDegree := by
  have hbase : (1 + Polynomial.X + Polynomial.C c : Polynomial R) = Polynomial.X + Polynomial.C (1 + c) := by
    rw [map_add, map_one]; ring
  have hb2 : (1 + Polynomial.C c : Polynomial R) = Polynomial.C (1 + c) := by
    rw [map_add, map_one, add_comm]
  rw [hbase, hb2, ← map_pow]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow_X_add_C]; exact hs
  · rw [Polynomial.natDegree_pow_X_add_C, Polynomial.natDegree_C]; exact hs

lemma egns_hg (s : ℕ) (hs : 0 < s) : 0 < (egns_gInner s).natDegree := by
  have h := egns_natDeg s hs (R := MvPolynomial (Fin 0) ℚ) 0
  simpa [egns_gInner] using h

lemma egns_hq (s : ℕ) (hs : 0 < s) : 0 < (egns_qOuter s).natDegree := by
  have h := egns_natDeg s hs (R := MvPolynomial (Fin 1) ℚ) (MvPolynomial.X 0)
  simpa [egns_qOuter] using h

lemma egns_fsC {R : Type*} [CommSemiring R] {n : ℕ} (r : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes]
  simp [MvPolynomial.algebraMap_eq]

lemma egns_fsX0 : (MvPolynomial.finSuccEquiv ℚ 0) (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℚ 0) (MvPolynomial.X 0) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero]

lemma egns_fsX0' : (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 0) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero]

lemma egns_fsX1 : (MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X (1 : Fin 2)) =
    Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
  simpa using (MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := (0 : Fin 1)))

lemma egns_coeffSub_inj (s : ℕ) (hs : 0 < s) : Function.Injective (egns_coeffSub s) := by
  have hg : 0 < (egns_gInner s).natDegree := egns_hg s hs
  have key : ∀ p : MvPolynomial (Fin 1) ℚ,
      (MvPolynomial.finSuccEquiv ℚ 0) (egns_coeffSub s p) =
        ((MvPolynomial.finSuccEquiv ℚ 0) p).comp (egns_gInner s) := by
    intro p
    have h : ((MvPolynomial.finSuccEquiv ℚ 0 :
          MvPolynomial (Fin 1) ℚ →+* Polynomial (MvPolynomial (Fin 0) ℚ)).comp (egns_coeffSub s))
        = (Polynomial.compRingHom (egns_gInner s)).comp
          (MvPolynomial.finSuccEquiv ℚ 0 :
            MvPolynomial (Fin 1) ℚ →+* Polynomial (MvPolynomial (Fin 0) ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change (MvPolynomial.finSuccEquiv ℚ 0) (egns_coeffSub s (MvPolynomial.C r)) =
          (Polynomial.compRingHom (egns_gInner s)) ((MvPolynomial.finSuccEquiv ℚ 0) (MvPolynomial.C r))
        rw [show egns_coeffSub s (MvPolynomial.C r) = MvPolynomial.C r by
          simp [egns_coeffSub]]
        simp only [Polynomial.coe_compRingHom]
        rw [egns_fsC, Polynomial.C_comp]
      · intro i
        fin_cases i
        change (MvPolynomial.finSuccEquiv ℚ 0) (egns_coeffSub s (MvPolynomial.X 0)) =
          (Polynomial.compRingHom (egns_gInner s)) ((MvPolynomial.finSuccEquiv ℚ 0) (MvPolynomial.X 0))
        simp only [egns_coeffSub, MvPolynomial.eval₂Hom_X', map_sub, map_add, map_pow, map_one,
          Polynomial.coe_compRingHom, egns_fsX0]
        simp [egns_gInner, Polynomial.X_comp]
    exact congrFun (congrArg DFunLike.coe h) p
  intro a b hab
  have h2 : ((MvPolynomial.finSuccEquiv ℚ 0) a).comp (egns_gInner s) =
      ((MvPolynomial.finSuccEquiv ℚ 0) b).comp (egns_gInner s) := by
    rw [← key a, ← key b, hab]
  exact (MvPolynomial.finSuccEquiv ℚ 0).injective
    (positive_degree_comp_injective (egns_gInner s) hg h2)

lemma egns_hom_finSucc (s : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.finSuccEquiv ℚ 1) (EqualGroupNestedSubstitution.hom s p) =
      (Polynomial.map (egns_coeffSub s) ((MvPolynomial.finSuccEquiv ℚ 1) p)).comp (egns_qOuter s) := by
  have h : ((MvPolynomial.finSuccEquiv ℚ 1 :
        MvPolynomial (Fin 2) ℚ →+* Polynomial (MvPolynomial (Fin 1) ℚ)).comp (EqualGroupNestedSubstitution.hom s))
      = ((Polynomial.compRingHom (egns_qOuter s)).comp (Polynomial.mapRingHom (egns_coeffSub s))).comp
        (MvPolynomial.finSuccEquiv ℚ 1 :
          MvPolynomial (Fin 2) ℚ →+* Polynomial (MvPolynomial (Fin 1) ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (MvPolynomial.finSuccEquiv ℚ 1) (EqualGroupNestedSubstitution.hom s (MvPolynomial.C r)) =
        (Polynomial.compRingHom (egns_qOuter s))
          ((Polynomial.mapRingHom (egns_coeffSub s)) ((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.C r)))
      rw [show EqualGroupNestedSubstitution.hom s (MvPolynomial.C r) = MvPolynomial.C r by
        simp [EqualGroupNestedSubstitution.hom]]
      simp only [Polynomial.coe_compRingHom, Polynomial.coe_mapRingHom]
      rw [egns_fsC, Polynomial.map_C, Polynomial.C_comp,
        show egns_coeffSub s (MvPolynomial.C r) = MvPolynomial.C r by simp [egns_coeffSub]]
    · intro i
      fin_cases i
      · change (MvPolynomial.finSuccEquiv ℚ 1) (EqualGroupNestedSubstitution.hom s (MvPolynomial.X 0)) =
          (Polynomial.compRingHom (egns_qOuter s))
            ((Polynomial.mapRingHom (egns_coeffSub s)) ((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 0)))
        simp only [EqualGroupNestedSubstitution.hom, Fin.isValue, if_true,
          MvPolynomial.eval₂Hom_X', map_sub, map_add, map_pow, map_one,
          Polynomial.coe_compRingHom, Polynomial.coe_mapRingHom, egns_fsX0', egns_fsX1]
        simp [egns_qOuter, egns_coeffSub, Polynomial.X_comp]
      · change (MvPolynomial.finSuccEquiv ℚ 1) (EqualGroupNestedSubstitution.hom s (MvPolynomial.X 1)) =
          (Polynomial.compRingHom (egns_qOuter s))
            ((Polynomial.mapRingHom (egns_coeffSub s)) ((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 1)))
        have hne : ((1 : Fin 2) = 0) = False := by decide
        simp only [EqualGroupNestedSubstitution.hom, MvPolynomial.eval₂Hom_X', hne, if_false,
          map_sub, map_add, map_pow, map_one, egns_fsX1,
          Polynomial.coe_compRingHom, Polynomial.coe_mapRingHom]
        rw [Polynomial.map_C, Polynomial.C_comp]
        simp [egns_coeffSub]
  exact congrFun (congrArg DFunLike.coe h) p

theorem equal_group_nested_substitution_injective (s : ℕ) (hs : 0 < s) :
    Function.Injective (EqualGroupNestedSubstitution.hom s) := by
  have hf : Function.Injective (egns_coeffSub s) := egns_coeffSub_inj s hs
  have hq : 0 < (egns_qOuter s).natDegree := egns_hq s hs
  have hinj : Function.Injective
      (fun p : Polynomial (MvPolynomial (Fin 1) ℚ) =>
        (p.map (egns_coeffSub s)).comp (egns_qOuter s)) :=
    triangular_polynomial_substitution_injective _ hf _ hq
  intro a b hab
  have h2 : (Polynomial.map (egns_coeffSub s) ((MvPolynomial.finSuccEquiv ℚ 1) a)).comp (egns_qOuter s) =
      (Polynomial.map (egns_coeffSub s) ((MvPolynomial.finSuccEquiv ℚ 1) b)).comp (egns_qOuter s) := by
    rw [← egns_hom_finSucc s a, ← egns_hom_finSucc s b, hab]
  exact (MvPolynomial.finSuccEquiv ℚ 1).injective (hinj h2)
