import AFTD.Prelude

/-!
# op4040_mixed_coordinate_exists

Topic: combinatorics   Node: e50927fe3b36

Provenance: helper lemma. OP-4040. IN-2560. Mixed radial midpoint construction for constant distance sums related to arXiv:2612.17520 and arXiv:2612.00830.

The mixed coordinate on positive x has a two-sided inverse on the positive ray for p at least two.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Real Filter Topology

theorem op4040_mixed_coordinate_exists (p : ℕ) (hp : 2 ≤ p) :
    ∃ ρ : ℝ → ℝ, (∀ a : ℝ, 0 < a → 0 < ρ a) ∧
      (∀ a : ℝ, 0 < a → a*(Real.sinh (ρ a))^2*(Real.cosh (ρ a))^(2*(p-1))=1) ∧
      (∀ x : ℝ, 0 < x → ρ (1/((Real.sinh x)^2*(Real.cosh x)^(2*(p-1)))) = x) := by
  let F := fun t : ℝ => (sinh t)^2*(cosh t)^(2*(p-1))
  have mono : StrictMonoOn F (Set.Ici 0) := by
    intro x hx y hy h
    have sx := sinh_nonneg_iff.mpr (show 0 ≤ x from hx)
    have sy := sinh_strictMono h
    have cx := cosh_pos x
    have cy := cosh_strictMonoOn hx hy h
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (pow_lt_pow_left₀ sy sx (by decide : (2:ℕ) ≠ 0))
      (pow_le_pow_left₀ cx.le cy.le _) (sq_nonneg _) (by positivity)
  have get (a : ℝ) : ∃ x, 0 < a → 0 < x ∧ F x = 1/a := by
    by_cases ha : 0 < a
    · let b := 1+1/a
      have h : 0 < b := by unfold b; positivity
      have e : 1/a ≤ F b := by
        have l := self_le_sinh_iff.mpr h.le
        have j := one_le_pow₀ (one_le_cosh b) (n:=2*(p-1))
        exact le_trans (by unfold b at *; nlinarith [show 0 < 1/a by positivity] : 1/a ≤ (sinh b)^2)
          (le_mul_of_one_le_right (sq_nonneg _) j)
      obtain ⟨x,hx,ex⟩ := intermediate_value_Icc h.le (show ContinuousOn F _ from by unfold F; fun_prop)
        (show 1/a ∈ Set.Icc (F 0) (F b) from ⟨by simp [F]; positivity,e⟩)
      refine ⟨x,fun _ => ⟨hx.1.lt_of_ne ?_,ex⟩⟩
      rintro rfl
      have : 0 < F 0 := ex.symm ▸ (by positivity : 0 < 1/a)
      simp [F] at this
    · exact ⟨0,fun h => (ha h).elim⟩
  choose ρ hρ using get
  refine ⟨ρ,fun a ha => (hρ a ha).1,fun a ha => ?_,fun x hx => ?_⟩
  · rw [mul_assoc]
    change a*F (ρ a) = 1
    rw [(hρ a ha).2]; field_simp
  · have hs := sinh_pos_iff.mpr hx
    have hc := cosh_pos x
    have h : 0 < 1/F x := by unfold F; positivity
    apply mono.injOn ((hρ _ h).1.le) hx.le
    rw [(hρ _ h).2,one_div,one_div,inv_inv]
