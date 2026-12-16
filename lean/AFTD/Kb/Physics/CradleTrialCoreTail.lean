import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialWeightTails

/-!
# cradle_trial_core_tail

Topic: classical_mechanics   Node: cdafbac41f63

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Push the sum to natural numbers by Fin.val. For M≥10⁸ take R=M/10⁸ in cradle_trial_weight_tails and use the tail estimate. For smaller M use the total bound at R=1.

Let 1≤M≤J. Suppose nonnegative weights Z on labels 0 through n satisfy Zⱼ≤10⁸J/(J²+j²) outside H. Outside both H and the closed label interval [10⁸J/M,MJ/10⁸] the sum of Z is at most 10²⁰/(2M+1).
-/

open Finset

theorem cradle_trial_core_tail {n : ℕ} {M J : ℝ} (pM : 1 ≤ M) (big : M ≤ J)
    (Z : Fin (n+1) → ℝ) (H : Finset (Fin (n+1)))
    (pz : ∀ j, 0 ≤ Z j)
    (bound : ∀ j ∉ H, Z j ≤ 10^8*J/(J^2+(j.val:ℝ)^2)) :
    let G := (Finset.univ : Finset (Fin (n+1))).filter
      (fun j => 10^8*J/M ≤ j.val ∧ (j.val:ℝ) ≤ M*J/10^8)
    (∑ j ∈ Gᶜ \ H, Z j) ≤ 10^20/(2*M+1) := by
  intro G
  let f := fun j : ℕ => J/(J^2+(j:ℝ)^2)
  let U := Gᶜ \ H
  have jp : 1 ≤ J := pM.trans big
  have mp : 0 < M := by linarith
  have pf (j) : 0 ≤ f j := by unfold f;positivity
  have mono : U.image Fin.val ⊆ range (n+1) := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr j.isLt
  have h : (∑ j ∈ U, Z j) ≤ 10^8*∑ j ∈ U.image Fin.val, f j := by
    rw [Finset.sum_image Fin.val_injective.injOn,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (bound j (Finset.mem_sdiff.mp hj).2).trans_eq (mul_div_assoc _ _ _)
  apply h.trans
  rw [le_div_iff₀ (by positivity)]
  by_cases m : 10^8 ≤ M
  · let R := M/10^8
    have r : 1 ≤ R := by unfold R; linarith
    have rj : R ≤ J := by unfold R;linarith
    let F := (Finset.range (n+1)).filter (fun j : ℕ => (j:ℝ) < J/R ∨ R*J < j)
    have sub : U.image Fin.val ⊆ F := by
      intro l hl
      refine Finset.mem_filter.mpr ⟨mono hl,?_⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
      have e := Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1
      have eq : J/R=10^8*J/M := by unfold R;ring
      have ef : R*J=M*J/10^8 := by unfold R;ring
      rw [eq,ef]
      by_contra! b
      exact e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)
    have s : (∑ j ∈ U.image Fin.val, f j) ≤ 6/R :=
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pf j)).trans
        (cradle_trial_weight_tails r rj (n+1)).2
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤10^8)) (by positivity))
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < R)]
    unfold R
    linarith only [m]
  have s : (∑ j ∈ U.image Fin.val, f j) ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg mono (fun j _ _ => pf j)).trans
      (cradle_trial_weight_tails (by norm_num : (1:ℝ)≤1) jp (n+1)).1
  linarith only [mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ 2*M+1),m]
