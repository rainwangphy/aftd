import AFTD.Prelude
import AFTD.Kb.Tcs.ForestGramPolynomial
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.M

/-!
# forest_gram_rank_affine

Topic: combinatorics   Node: 105458e03903

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. In a determinant expansion using rows of a rank-one increment, two or more replaced rows are proportional. The single-row terms are linear in the perturbation, and each compressed Gram increment still has rank at most one.

For every complex m by 4 matrix W the function X ↦ forest_gram_polynomial W (I+X) satisfies forest_rank_affine.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_det_update {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ∃ L : Matrix n n ℂ →ₗ[ℝ] ℂ, ∀ u v : n → ℂ,
      (A + vecMulVec u v).det = A.det + L (vecMulVec u v) := by
  classical
  let L : Matrix n n ℂ →ₗ[ℝ] ℂ := {
    toFun := fun M => ∑ i, (A.updateRow i (M i)).det
    map_add' := by
      intro M N
      rw [← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ => Matrix.det_updateRow_add A i (M i) (N i)
    map_smul' := by
      intro r M
      simp only [RingHom.id_apply,Finset.smul_sum]
      refine sum_congr rfl fun i _ => ?_
      change (A.updateRow i (r • M i)).det = r • _
      simp only [Complex.real_smul,show r • M i = (r:ℂ) • M i by
        funext j; simp [Complex.real_smul],det_updateRow_smul] }
  refine ⟨L,fun u v => ?_⟩
  let B := vecMulVec u v
  let D := (detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ)
  rw [add_comm A]
  change D ((fun i => B i) + (fun i => A i)) = _
  rw [D.map_add_univ]
  have h (s : Finset n) : D (s.piecewise B A) =
      (if s = ∅ then A.det else 0) +
      ∑ i : n, if s = {i} then (A.updateRow i (B i)).det else 0 := by
    rcases lt_trichotomy s.card 1 with he|he|he
    · have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst s
      rw [show (∅ : Finset n).piecewise B A = A by funext k; simp [piecewise]]
      simp [Matrix.det,D]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
      have eq : ({i} : Finset n).piecewise B A = A.updateRow i (B i) := by
        funext k l
        by_cases hk : k = i <;> simp [piecewise,updateRow_apply,hk]
      rw [eq]
      simp [Matrix.det,D]
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp he
    have hne : s ≠ ∅ := by intro e; simp [e] at he
    have hn (k : n) : s ≠ {k} := by intro e; simp [e] at he
    simp only [if_neg hne,if_neg (hn _),sum_const_zero,zero_add]
    let C : Matrix n n ℂ := Matrix.of (s.piecewise B A)
    have hi' : C = C.updateRow i (u i • v) := by
      ext k l
      by_cases hk : k = i <;> simp [C,B,vecMulVec_apply,piecewise,updateRow_apply,hk,hi]
    let E := C.updateRow i v
    have hj' : E = E.updateRow j (u j • v) := by
      ext k l
      by_cases hk : k = j <;> simp [E,C,B,vecMulVec_apply,piecewise,updateRow_apply,hk,hj,hij.symm]
    change C.det = 0
    conv_lhs => rw [hi',det_updateRow_smul]
    change u i * E.det = 0
    rw [hj',det_updateRow_smul,det_zero_of_row_eq hij]
    · ring
    funext k
    simp [E,updateRow_apply,hij]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp [L,B]

theorem forest_gram_rank_affine {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ) :
    forest_rank_affine (fun X => forest_gram_polynomial W (1 + X)) := by
  classical
  intro X
  let B (s : Finset (Fin m)) : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix s s ℂ := {
    toFun := fun Y => (W * Y.map Complex.ofRealHom * Wᴴ).submatrix Subtype.val Subtype.val
    map_add' := by
      intro Y Z
      rw [show (Y + Z).map Complex.ofRealHom = Y.map Complex.ofRealHom + Z.map Complex.ofRealHom by
        ext; simp,Matrix.mul_add, Matrix.add_mul]
      rfl
    map_smul' := by
      intro r Y
      rw [Matrix.map_smul Complex.ofRealHom r (by intro a; simp [Complex.real_smul]),
        Matrix.mul_smul, Matrix.smul_mul]
      rfl }
  choose L hL using fun s => forest_det_update (B s (1+X))
  let T (s : Finset (Fin m)) := (Complex.reCLM.toLinearMap.comp
    ((L s).comp (B s))).smulRight (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ))
  refine ⟨∑ s, T s,fun u v => ?_⟩
  have he (s : Finset (Fin m)) :
      (B s (1+(X+vecMulVec u v))).det =
        (B s (1+X)).det + L s (B s (vecMulVec u v)) := by
    rw [← add_assoc,map_add (B s) (1+X)]
    let U := (fun i => (u i:ℂ))
    let V := (fun i => (v i:ℂ))
    have hB : B s (vecMulVec u v) =
        vecMulVec ((W *ᵥ U) ∘ Subtype.val) ((V ᵥ* Wᴴ) ∘ Subtype.val) := by
      change (W * (vecMulVec u v).map Complex.ofRealHom * Wᴴ).submatrix _ _ = _
      rw [show (vecMulVec u v).map Complex.ofRealHom = vecMulVec U V by
        ext; simp [U,V,vecMulVec_apply],Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
      rfl
    rw [hB,hL]
  unfold forest_gram_polynomial
  dsimp only
  rw [LinearMap.sum_apply,← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  change MvPolynomial.C (B s (1 + (X + vecMulVec u v))).det.re * _ =
    MvPolynomial.C (B s (1 + X)).det.re * _ + (L s (B s (vecMulVec u v))).re • _
  rw [he,Complex.add_re,map_add,add_mul,MvPolynomial.smul_eq_C_mul]
