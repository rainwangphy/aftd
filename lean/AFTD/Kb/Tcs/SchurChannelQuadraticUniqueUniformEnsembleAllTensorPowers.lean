import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordSupport
import AFTD.Kb.Tcs.SchurPhaseDistinctTwists
import AFTD.Kb.Tcs.SchurPhaseSinglePairCount
import AFTD.Kb.Tcs.SchurPhaseChordReindex
import AFTD.Kb.Tcs.SchurPhaseChordRange
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.SchurPhaseChordFace
import AFTD.Kb.Tcs.SchurPhaseTensorTransfer
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.SchurPhaseChordMoments
import AFTD.Kb.Tcs.SchurToroidalPositiveRange

/-!
# schur_channel_quadratic_unique_uniform_ensemble_all_tensor_powers

Topic: quantum   Node: b140a0f4862b

Provenance: formalization of a published result. Source: arXiv:2003.14405, OP-4043

For every integer r ≥ 4, with n = 2r - 1 and D = (r - 1)(r - 2), there exists a complex n by n correlation matrix C of ordinary rank r and D distinct matrices P_a = u_a u_a* with every coordinate of u_a of modulus one, such that C = (1/D) ∑_a P_a, and for every integer k ≥ 1, every finite convex decomposition of the Kronecker power C^{⊗k} into v v* with |v_i| = 1 on the n^k joint labels consists, after dropping zero weights and merging identical matrices, of all D^k products P_{a_1} ⊗ ... ⊗ P_{a_k}, each of weight D^{-k}.
-/

set_option maxHeartbeats 1800000
open SC4043 Finset
open scoped ComplexConjugate

open scoped BigOperators Kronecker ComplexOrder Classical in
/-- OP-4043: Existence of a Schur channel correlation matrix of ordinary rank r whose all tensor powers admit a unique uniform rank-one phase decomposition. -/
theorem schur_channel_quadratic_unique_uniform_ensemble_all_tensor_powers :
    ∀ (r : ℕ) (hr : 4 ≤ r),
      let n := 2 * r - 1
      let D := (r - 1) * (r - 2)
      ∃ (C : Matrix (Fin n) (Fin n) ℂ)
        (u : Fin D → Fin n → ℂ)
        (P : Fin D → Matrix (Fin n) (Fin n) ℂ),
        (C.PosSemidef ∧ ∀ i, C i i = 1) ∧
        C.rank = r ∧
        (∀ a, P a = Matrix.vecMulVec (u a) (star (u a))) ∧
        (∀ a i, ‖u a i‖ = 1) ∧
        Function.Injective P ∧
        C = (1 / (D : ℂ)) • ∑ a, P a ∧
        ∀ (k : ℕ) (hk : 1 ≤ k),
          let P_prod := fun (a : Fin k → Fin D) (i j : Fin k → Fin n) =>
            ∏ t : Fin k, P (a t) (i t) (j t)
          let C_pow := fun (i j : Fin k → Fin n) =>
            ∏ t : Fin k, C (i t) (j t)
          ∀ (M : Type) [Fintype M] (w : M → ℝ) (v : M → (Fin k → Fin n) → ℂ),
            (∀ m, 0 ≤ w m) →
            (∑ m, w m = 1) →
            (∀ m x, ‖v m x‖ = 1) →
            (∑ m, (w m : ℂ) • Matrix.vecMulVec (v m) (star (v m)) = C_pow) →
            (∀ m, 0 < w m → ∃ a : Fin k → Fin D, Matrix.vecMulVec (v m) (star (v m)) = P_prod a) ∧
            (∀ a : Fin k → Fin D,
              (∑ m, if Matrix.vecMulVec (v m) (star (v m)) = P_prod a then w m else 0) =
                (1 / (D : ℝ)) ^ k) := by
  intro r hr n D
  let m := r - 2
  have hm : 1 < m := by unfold m; omega
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  let e : Fin n ≃ Row (Fin m) := Fintype.equivOfCardEq (by
    simp [n,m,Row]
    omega)
  let g : Fin D ≃ Face (Fin m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,schur_phase_single_pair_count]
    unfold D
    rw [show r - 1 = m + 1 by unfold m; omega])
  obtain ⟨u,hu,ht⟩ := schur_phase_distinct_twists m
  let o := e.symm anchor
  let c := e.symm ctrl
  let U (a : Fin D) (i : Fin n) := word u (liftLabel (g a)) (e i)
  let P (a) := Matrix.vecMulVec (U a) (star (U a))
  let q := 1 / (D:ℝ)
  have dp : 0 < D := Nat.mul_pos (by omega) (by omega)
  have qp : 0 < q := by unfold q; positivity
  let C := ∑ a, (q:ℂ) • P a
  have ps := schur_toroidal_positive_range (fun _ : Fin D => q) (fun _ => qp) U
  have rr := schur_phase_chord_reindex e g u C ps.2
  have unit (a i) : ‖U a i‖ = 1 := word_unit u hu _ _
  have norm (a) : U a o = 1 := by simp [U,o,anchor,word]
  have avg (i j) : C i j = (q:ℂ) * ∑ a, U a i * star (U a j) := by
    unfold C
    rw [Matrix.sum_apply,mul_sum]
    rfl
  have diag (i) : C i i = 1 := by
    have h (a) : U a i * star (U a i) = 1 := (SC2303.phase _).mp (unit a i)
    rw [avg]
    simp_rw [h]
    have nz : (D:ℂ) ≠ 0 := by positivity
    simp [q,nz]
  obtain ⟨s,t⟩ := schur_phase_chord_separation u hu
  have sep (a b z) (h : ∀ i, U a i = U b i ∨ U a i = z * U b i) : a=b := by
    apply g.injective
    apply lift_inj
    apply s _ _ z
    intro j
    simpa only [U,e.apply_symm_apply] using h (e.symm j)
  have two (i a) : ∃ d, ∀ b, (i=c ∨ U b c = U a c) → U b i = U a i ∨ U b i = d := by
    obtain ⟨d,hd⟩ := t (e i) (liftLabel (g a))
    refine ⟨d,fun b h => hd (liftLabel (g b)) ?_⟩
    rcases h with hc|hc
    · left; rw [hc]; exact e.apply_symm_apply _
    · right; simpa only [U,c,e.apply_symm_apply] using hc
  have keys (a) : ∃ K : Fin n → Fin n → ℂ, ∀ b,
       (∑ i, ∑ j, K i j * (U b i * star (U b j))) = if a=b then 1 else 0 := by
    obtain ⟨f,⟨K,hK⟩,hf⟩ := (schur_phase_chord_face u hu ht).2 (g a)
    refine ⟨fun i j => K (e i) (e j),fun b => ?_⟩
    have hx := hf (g b)
    simp only [g.injective.eq_iff] at hx
    rw [← hx,← hK]
    exact Fintype.sum_equiv e _ _ fun _ => Fintype.sum_equiv e _ _ fun _ => rfl
  refine ⟨C,U,P,⟨ps.1,diag⟩,?_,fun _ => rfl,unit,?_,?_,?_⟩
  · rw [rr.1,Fintype.card_fin]
    unfold m; omega
  · intro a b hp
    apply sep a b 1
    intro i
    left
    have h : U a i * star (U a o) = U b i * star (U b o) := congrFun (congrFun hp i) o
    simpa only [norm,star_one,mul_one] using h
  · unfold C q
    rw [← smul_sum]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  intro k hk P_prod C_pow M inst w v hw hs hv he
  apply schur_phase_tensor_transfer o c U unit norm sep two C q avg keys
    (schur_phase_chord_support e g u hu ht C q rr.2 avg) k M w v hw hs hv diag
  intro x y
  have h := congrFun (congrFun he x) y
  rw [Matrix.sum_apply] at h
  exact h
