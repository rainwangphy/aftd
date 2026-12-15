import AFTD.Prelude
import AFTD.Kb.Tcs.ForestSecondNonneg
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.ForestDifferenceRules
import AFTD.Kb.Tcs.ForestLocalTestPath
import AFTD.Kb.Tcs.ForestLocalTest

/-!
# forest_second_zero

Topic: combinatorics   Node: 39ca0d5e2e5f

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. A coordinate merge has value minus the corresponding mixed difference by two shears. Nonnegativity forces vanishing on basis pairs. The parallelogram identity extends this twice from basis vectors to arbitrary vectors.

Assume forest_local_test F G H and F(Eᵢⱼ+Eⱼᵢ)≥0 for each pair of distinct coordinate indices. Then all mixed second differences Dᵥ D_w F vanish at zero.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_difference_zero {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (v : Fin 4 → ℝ) : forest_difference v F 0 = 0 := by
  simpa using (forest_local_test_path h v v v 1 0 0).1

theorem forest_zero_from_basis (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (hf : forest_rank_affine f)
    (hp : ∀ v, 0 ≤ forest_difference v f 0)
    (hz : ∀ i : Fin 4, forest_difference (Pi.single i 1) f 0 = 0) (v : Fin 4 → ℝ) :
    forest_difference v f 0 = 0 := by
  have hadd (u w : Fin 4 → ℝ) (hu : forest_difference u f 0 = 0) (hw : forest_difference w f 0 = 0) :
      forest_difference (u+w) f 0 = 0 := by
    have he := (forest_difference_quadratic f hf 0 u w 1).2
    rw [one_smul,hu,hw] at he
    linarith [hp (u+w),hp (u+(-1:ℝ) • w)]
  have hs (s : Finset (Fin 4)) :
      forest_difference (∑ i ∈ s, v i • (Pi.single i (1:ℝ) : Fin 4 → ℝ)) f 0 = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have he := (forest_difference_quadratic f hf 0 v v 0).1
      simpa using he
    | @insert i s hi ih =>
      rw [sum_insert hi]
      apply hadd _ _ _ ih
      rw [(forest_difference_quadratic f hf 0 _ v _).1,hz,mul_zero]
  have he : (∑ i : Fin 4, v i • (Pi.single i (1:ℝ) : Fin 4 → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [he] using hs univ

theorem forest_local_merge {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (u v : Fin 4 → ℝ) :
    F (vecMulVec u v + vecMulVec v u) = -forest_difference u (forest_difference v F) 0 := by
  let x := u+v
  let y := u-v
  have hsum : vecMulVec u v + vecMulVec v u = (1/2:ℝ) • forest_square x + (-1/2:ℝ) • forest_square y := by
    ext i j
    simp [x,y,forest_square,vecMulVec_apply]
    ring
  have he : forest_difference x (forest_difference y F) 0 = 4 * forest_difference u (forest_difference v F) 0 := by
    have ht : (2:ℝ) • v+(1:ℝ) • y = x := by unfold y x; module
    have h2 : forest_difference ((2:ℝ) • v) (forest_difference y F) 0 = 2^2*forest_difference v (forest_difference y F) 0 :=
      (forest_difference_quadratic _ (forest_difference_rules F h.1 y).1 0 v v 2).1
    have h3 := (forest_difference_rules F h.1 v).2.2.2 u (-1)
    rw [show u+(-1:ℝ) • v = y by unfold y; module] at h3
    rw [← ht,(forest_difference_rules F h.1 y).2.2.2,h2,
      (forest_difference_rules F h.1 v).2.2.1 y,h3]
    norm_num
  have h1 := (forest_difference_rules F h.1 x).2.1 0 (1/2)
  have h2 := (forest_difference_rules _ (forest_difference_rules F h.1 y).1 x).2.1 0 (1/2)
  rw [zero_add,forest_difference_zero h,h.2.2.2.1] at h1
  rw [zero_add,forest_difference_zero h,he] at h2
  rw [hsum,(forest_difference_rules F h.1 y).2.1,h1,h2]
  ring

theorem forest_second_zero {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (hm : ∀ i j : Fin 4, i ≠ j →
      0 ≤ F (vecMulVec (Pi.single i 1) (Pi.single j 1) +
        vecMulVec (Pi.single j 1) (Pi.single i 1))) (v w : Fin 4 → ℝ) :
    forest_difference v (forest_difference w F) 0 = 0 := by
  have h0 (i j : Fin 4) : forest_difference (Pi.single i 1) (forest_difference (Pi.single j 1) F) 0 = 0 := by
    by_cases he : i = j
    · subst j
      let u : Fin 4 → ℝ := Pi.single i 1
      have hh := (forest_difference_rules F h.1 u).2.2.2 0 1
      rw [one_smul,zero_add] at hh
      change forest_difference u (forest_difference u F) 0 = 0
      rw [hh]
      rw [forest_difference,show forest_square 0 = 0 by ext; simp [forest_square],add_zero,sub_self]
    have ht := hm i j he
    rw [forest_local_merge h] at ht
    exact le_antisymm (neg_nonneg.mp ht) (forest_second_nonneg h _ _)
  apply forest_zero_from_basis _ (forest_difference_rules F h.1 w).1 (fun u => forest_second_nonneg h u w) _ v
  intro i
  rw [(forest_difference_rules F h.1 _).2.2.1 w]
  exact forest_zero_from_basis _ (forest_difference_rules F h.1 _).1
    (fun u => forest_second_nonneg h u _) (fun j => h0 j i) w
