import AFTD.Prelude

/-!
# max_sum_matching_pairwise_midpoints

Topic: combinatorics   Node: 86c9715f3712

Provenance: helper lemma. Two-edge exchange for OP-4871 from experiment 99529. Compare the stronger planar radii lemma in arXiv:2612.49330, Section 2.

In any real normed space, if no permutation of the n pairs of labelled endpoints increases total length, the distance between any two midpoints is at most the sum of their half lengths.
-/

theorem max_sum_matching_pairwise_midpoints (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (p : Fin n × Bool → E)
    (hmax : ∀ σ : Equiv.Perm (Fin n × Bool),
      (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
        ∑ i : Fin n, ‖p (i,false) - p (i,true)‖) (i j : Fin n) :
    ‖(1 / 2 : ℝ) • (p (i,false) + p (i,true)) -
      (1 / 2 : ℝ) • (p (j,false) + p (j,true))‖ ≤
      ‖p (i,false) - p (i,true)‖ / 2 + ‖p (j,false) - p (j,true)‖ / 2 := by
  by_cases e : i = j
  · subst j
    rw [sub_self,norm_zero]
    positivity
  let σ := Equiv.swap (i,true) (j,false)
  let f := fun k => ‖p (σ (k,false)) - p (σ (k,true))‖
  let g := fun k => ‖p (k,false) - p (k,true)‖
  have hi : σ (i,false) = (i,false) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [e])
  have hj : σ (j,true) = (j,true) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm e]) (by simp)
  have fi : f i = ‖p (i,false) - p (j,false)‖ := by
    dsimp only [f]
    rw [hi, show σ (i,true) = (j,false) from Equiv.swap_apply_left _ _]
  have fj : f j = ‖p (i,true) - p (j,true)‖ := by
    dsimp only [f]
    rw [hj, show σ (j,false) = (i,true) from Equiv.swap_apply_right _ _]
  have rest : ∑ k ∈ (Finset.univ.erase i).erase j, f k =
      ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    have ki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have kj := (Finset.mem_erase.mp hk).1
    have fix (b : Bool) : σ (k,b) = (k,b) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [ki]) (by simp [kj])
    simp only [f,g,fix]
  have sum : ∑ k, f k ≤ ∑ k, g k := hmax σ
  have jm : j ∈ Finset.univ.erase i := by simp [Ne.symm e]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ g (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f jm, ← Finset.add_sum_erase _ g jm,
      rest,fi,fj] at sum
  rw [← smul_sub,norm_smul,Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    show p (i,false) + p (i,true) - (p (j,false) + p (j,true)) =
      p (i,false) - p (j,false) + (p (i,true) - p (j,true)) by abel]
  change _ ≤ g i / 2 + g j / 2
  linarith only [sum,norm_add_le (p (i,false) - p (j,false)) (p (i,true) - p (j,true))]
