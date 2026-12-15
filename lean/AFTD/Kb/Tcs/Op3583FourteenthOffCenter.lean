import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SeventhMomentEquations
import AFTD.Kb.Tcs.Op3583SeventhDirections
import AFTD.Kb.Tcs.Op3583SeventhDesign
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_fourteenth_off_center

Topic: combinatorics   Node: 9b9a20b6ec12

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

For a finite nonempty indexed family in real Euclidean eight-space with all points away from the center, a constant fourteenth-power sum on a positive-radius sphere forces at least 240 indices. With exactly 240, the points are distinct, lie on a concentric sphere of positive radius and obey all spherical design moments through degree seven.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_fourteenth_off_center {ι : Type} [Fintype ι] [Nonempty ι]
    (a : ι → EuclideanSpace ℝ (Fin 8)) (c : EuclideanSpace ℝ (Fin 8))
    (R : ℝ) (hR : 0 < R) (ha : ∀ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 8), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 14) = K) :
    240 ≤ Fintype.card ι ∧
    (Fintype.card ι = 240 → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / (8+2*(l : ℝ))) else 0) := by
  let d := fun i => ‖a i - c‖
  let r := fun i => d i/R
  let v := fun i => (d i)⁻¹ • (a i-c)
  let t := fun i => (r i + (r i)⁻¹)/2
  have hd i : 0 < d i := norm_pos_iff.mpr (sub_ne_zero.mpr (ha i))
  have hr i : 0 < r i := div_pos (hd i) hR
  have hv i : ‖v i‖ = 1 := by
    have hi := hd i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hi.ne'
  have hnorm (u : EuclideanSpace ℝ (Fin 8)) (hu : ‖u‖ = 1) (i : ι) :
      ‖c + R • u - a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (v i))) := by
    rw [show c+R • u-a i = R • u-(a i-c) by abel,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg hR.le,hu,real_inner_smul_left]
    change (R*1)^2 - 2*(R*inner ℝ u (a i-c)) + (d i)^2 = _
    dsimp only [t,r,v]
    rw [real_inner_smul_right]
    have hi := hd i
    field_simp
    <;> ring
  obtain ⟨K,hK⟩ := hconst
  have hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, (r i)^7 * (t i - inner ℝ u (v i))^7) = C := by
    refine ⟨K/(2*R^2)^7,fun u hu => ?_⟩
    have hru : ‖c+R • u-c‖ = R := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu,mul_one]
    apply (eq_div_iff (by positivity)).2
    rw [← hK _ hru,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [show 14 = 2*7 from rfl,pow_mul,hnorm u hu]
    ring
  have hm := op3583_seventh_moment_equations v hv r t hc
  obtain ⟨hb,he⟩ := op3583_seventh_directions v hv r hr hm
  refine ⟨hb,fun heq => ?_⟩
  obtain ⟨hreq,hiv⟩ := he heq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hd' i : d i = d i₀ := (div_left_inj' hR.ne').mp (hreq i i₀)
  refine ⟨fun i j hij => hiv (by simp only [v,d,hij]),d i₀,hd i₀,hd',?_⟩
  have hc' (l : Fin 7) (u) (hu : ‖u‖ = 1) :
      (∑ i, r i₀^7 * op3583_radial l (t i₀) * op3583_angle l (inner ℝ u (v i))) = 0 := by
    refine Eq.trans ?_ (hm l u hu)
    apply sum_congr rfl
    intro i _
    dsimp only [t]
    rw [hreq i i₀]
  have hdsg := op3583_seventh_design v (r i₀) (hr i₀) hc'
  have hveq : v = fun i => (d i₀)⁻¹ • (a i-c) := by
    funext i
    dsimp only [v]
    rw [hd' i]
  rw [hveq] at hdsg
  exact hdsg
