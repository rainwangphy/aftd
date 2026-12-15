import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op3583QuarticRowPositive
import AFTD.Kb.Tcs.Op3583QuarticRowSum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3583_quartic_max_radius

Topic: combinatorics   Node: d866d8b176e2

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

For d ≥ 2, let the vectors have squared norms at most z_i ≤ 1 and include a unit vector. Suppose the quartic potential with 0 < t ≤ 1 is constant on the unit sphere. Then at least D(d,4) vectors are nonzero. If N = D(d,4), all vectors are unit, every z_i is one and the family is injective.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_max_radius {d N : ℕ} (hd : 2 ≤ d)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (z : Fin N → ℝ)
    (t : ℝ) (ht : 0 < t) (ht' : t^2 ≤ 1)
    (hz : ∀ i, ‖v i‖^2 ≤ z i) (hz' : ∀ i, z i ≤ 1)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K)
    (j : Fin N) (hj : ‖v j‖ = 1) :
    spherical_design_fisher_number d 4 ≤ {i : Fin N | v i ≠ 0}.ncard ∧
    (N = spherical_design_fisher_number d 4 →
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, z i = 1) ∧ Function.Injective v) := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by linarith
  have hN : 0 < N := by have := j.isLt; omega
  let D := (d : ℝ)+2
  let b := 8*D/(D+3*t^2)
  let e := 4*((d : ℝ)^2+4*d+6)/((d : ℝ)*((d : ℝ)+4+t^2))
  let T := 2*((d : ℝ)+3)/(d : ℝ)
  let X := fun i => ‖v i‖^2
  let F := fun (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) =>
    let y := inner ℝ u (v i)
    (D*y^2+2*z i*y-X i)^2 + T*(1-X i^2) +
      (z i^2-X i)*(b*z i*y+e*((d : ℝ)*y^2-X i)-4*y^2)
  have hp (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
      0 ≤ F u i ∧ (F u i = 0 → X i = 1) :=
    op3583_quartic_row_positive d (t^2) (X i) (z i) (inner ℝ u (v i)) hd2
      (sq_nonneg _) ht' (sq_nonneg _) ((hz i).trans (hz' i)) (hz i) (hz' i)
  have hr (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      ∑ i, F u i = N*T := op3583_quartic_row_sum hd v z t ht hc hN u hu
  have heq : (spherical_design_fisher_number d 4 : ℝ)*2 = (d : ℝ)*(d+3) := by
    have hh := Nat.add_one_mul_choose_eq d 1
    rw [Nat.choose_one_right] at hh
    have ha : spherical_design_fisher_number d 4 * 2 = d*(d+3) := by
      simp only [spherical_design_fisher_number,show Even 4 from ⟨2,rfl⟩,if_true,
        show 4/2 = 2 from rfl,show d+2-1=d+1 by omega,Nat.add_sub_cancel,
        show 2-1=1 from rfl,Nat.choose_one_right]
      nlinarith
    exact_mod_cast ha
  have hT : 0 < T := by unfold T; positivity
  have hdiag (i : Fin N) (hi : ‖v i‖ = 1) :
      F (v i) i = (spherical_design_fisher_number d 4 : ℝ)*T := by
    have hzi : z i = 1 := le_antisymm (hz' i) (by simpa [hi] using hz i)
    simp only [F,D,X,real_inner_self_eq_norm_sq,hi,hzi,one_pow,sub_self,zero_mul,
      mul_zero,add_zero,T]
    field_simp
    linear_combination -((d : ℝ)+3) * heq
  constructor
  · let s := {i : Fin N | v i ≠ 0}.toFinset
    have hj' : j ∈ s := by
      simp only [s,Set.mem_toFinset,Set.mem_ofPred_eq]
      exact norm_ne_zero_iff.mp (by rw [hj]; norm_num)
    have hs : ∑ i ∈ s, (F (v j) i - T) = 0 := by
      rw [sum_subset (subset_univ s) (by
        intro i _ hi
        have hv : v i = 0 := by simpa [s] using hi
        simp [F,X,hv]),sum_sub_distrib,hr _ hj]
      simp
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
    have hl := single_le_sum (f := F (v j)) (fun i _ => (hp (v j) i).1) hj'
    rw [hdiag j hj] at hl
    have hh : (spherical_design_fisher_number d 4 : ℝ) ≤ s.card :=
      le_of_mul_le_mul_right (by linarith) hT
    rw [Set.ncard_eq_toFinset_card']
    exact_mod_cast hh
  · intro h
    have off (i : Fin N) (hi : ‖v i‖ = 1) (l : Fin N) (hl : l ≠ i) :
        F (v i) l = 0 := by
      have hsum := hr (v i) hi
      rw [← add_sum_erase _ _ (mem_univ i),hdiag i hi,← h] at hsum
      have hzero : ∑ a ∈ univ.erase i, F (v i) a = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg (fun a _ => (hp (v i) a).1)).mp hzero l
        (mem_erase.mpr ⟨hl,mem_univ _⟩)
    have hunit (i : Fin N) : ‖v i‖ = 1 := by
      by_cases hi : i = j
      · exact hi ▸ hj
      have hi' : ‖v i‖^2 = 1 := (hp (v j) i).2 (off j hj i hi)
      nlinarith [norm_nonneg (v i)]
    refine ⟨hunit,fun i => le_antisymm (hz' i) (by simpa [hunit i] using hz i),?_⟩
    intro i l hil
    by_contra hne
    have he := off l (hunit l) i hne
    rw [← hil,hdiag i (hunit i),← h] at he
    exact (by positivity : (0:ℝ) < N*T).ne' he
