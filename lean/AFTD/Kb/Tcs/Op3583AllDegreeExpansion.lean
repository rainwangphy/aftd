import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583ExpansionCoefficientStep
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op3583_all_degree_expansion

Topic: combinatorics   Node: b18447501f02

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

For every real dimension parameter d ≥ 2 and natural p there are functions H_m, with H_0 constant one, that are angular eigenfunctions in degrees m ≤ p and expand every (t−u)^m for t ≥ 1 in the stated radial coefficients.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_all_degree_expansion (d : ℝ) (hd : 2 ≤ d) (p : ℕ) :
    ∃ H : ℕ → ℝ → ℝ, H 0 = (fun _ => 1) ∧
      (∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
        A (H m) = (m:ℝ)*(m+d-2)*H m z) ∧
      (∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
        ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u) := by
  let C := op3583_expansion_coefficient d
  have cz (n : ℕ) (t : ℝ) : C n 0 t = 1 := by
    simp [C,op3583_expansion_coefficient,op3583_radial_rec]
  induction p with
  | zero =>
    refine ⟨fun _ _ => 1,rfl,?_,?_⟩
    · intro m hm z A hA
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simpa using hA.1
    · intro m hm t _ u
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simp [op3583_expansion_coefficient,op3583_radial_rec]
  | succ p ih =>
    obtain ⟨H,h0,hA,hpow⟩ := ih
    let F := fun t u : ℝ => (t-u)^(p+1) -
      ∑ j ∈ range (p+1), C (p+1) (j+1) t * H (p-j) u
    let G := fun m => if m = p+1 then F 1 else H m
    have he (m) (hm : m ≤ p) : G m = H m := if_neg (by omega)
    refine ⟨G,(he 0 (by omega)).trans h0,?_,?_⟩
    · intro m hm z A ha
      rcases Nat.eq_or_lt_of_le hm with rfl|hm
      swap
      · rw [he m (by omega)]
        exact hA m (by omega) z A ha
      rw [show G (p+1) = F 1 from if_pos rfl]
      have hF : F 1 = (fun u => (1-u)^(p+1)) -
          ∑ j ∈ range (p+1), C (p+1) (j+1) 1 • H (p-j) := by
        ext u
        simp [F,Finset.sum_apply]
      rw [hF,map_sub,ha.2.1,map_sum,Pi.sub_apply,Finset.sum_apply]
      simp only [map_smul,smul_eq_mul,Pi.smul_apply,Nat.cast_add,Nat.cast_one]
      conv_rhs => rw [mul_sub]
      rw [mul_sub,← mul_assoc _ _ ((1-z)^p),hpow p le_rfl 1 le_rfl z]
      simp only [mul_sum]
      rw [sub_sub]
      apply congrArg₂ (· - ·)
      · ring
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ p := by simpa using hj
      rw [hA _ (by omega) z A ha,Nat.cast_sub hj']
      unfold C
      linear_combination -H (p-j) z * (op3583_expansion_coefficient_step d hd p j hj').2
    intro m hm t ht u
    rcases Nat.eq_or_lt_of_le hm with rfl|hm
    swap
    · rw [hpow m (by omega) t ht u]
      apply sum_congr rfl
      intro j _
      rw [he _ (by omega)]
    have hder (s : ℝ) (hs : 1 ≤ s) : HasDerivAt (fun v => F v u) 0 s := by
      have h1 : HasDerivAt (fun v => (v-u)^(p+1)) (((p:ℝ)+1)*(s-u)^p) s := by
        simpa using (((hasDerivAt_id' s).sub_const u).fun_pow (p+1))
      have h2 (j) (hj : j ∈ range (p+1)) :
          HasDerivAt (fun v => C (p+1) (j+1) v * H (p-j) u)
            ((((p:ℝ)+1)*C p j s) * H (p-j) u) s :=
        ((op3583_expansion_coefficient_step d hd p j (by simpa using hj)).1 s hs).mul_const _
      convert! h1.sub (HasDerivAt.fun_sum h2) using 1
      rw [hpow p le_rfl s hs u,mul_sum]
      simp only [C,mul_assoc,sub_self]
    have hconst : F t u = F 1 u := by
      have mono : MonotoneOn (fun v => F v u) (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _) (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hder v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => (hder v (interior_subset hv)).deriv.ge)
      have anti : AntitoneOn (fun v => F v u) (Set.Ici 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ici _) (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hder v (interior_subset hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => (hder v (interior_subset hv)).deriv.le)
      exact le_antisymm (anti (Set.mem_Ici.mpr le_rfl) ht ht) (mono (Set.mem_Ici.mpr le_rfl) ht ht)
    rw [sum_range_succ',Nat.sub_zero,show G (p+1) = F 1 from if_pos rfl,← hconst,
      show op3583_expansion_coefficient d (p+1) 0 t = 1 from cz _ _,one_mul]
    simp_rw [Nat.add_sub_add_right,fun j => he (p-j) (by omega)]
    dsimp only [F,C]
    ring
