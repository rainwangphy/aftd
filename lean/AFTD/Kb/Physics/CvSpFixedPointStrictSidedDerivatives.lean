import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Physics.CvSpSidedQuadraticRemainder
import AFTD.Kb.Physics.CvSpNormalizedOddsStrongLocalIncrease
import AFTD.Kb.Tcs.G

/-!
# cv_sp_fixed_point_strict_sided_derivatives

Topic: quantum_mechanics   Node: f95366455c48

Provenance: helper lemma. Strict fixed-point multipliers in the CV critical-window campaign OP-3076

Every binary series-parallel tree with shortest path and minimum cut at least two has an interior fixed point with strict drift on both sides and left and right derivatives both strictly greater than one.
-/

open Filter Set
open scoped Topology
open cv_negativity_hierarchical_unique_transition_sp_motifs

namespace CVSlopeWork

theorem sided_derivative_lower (f : ℝ → ℝ) (r ε c L R : ℝ) (he : 0<ε)
    (hinc : ∀ x y : ℝ, r-ε≤x → x≤y → y≤r+ε → c*(y-x) ≤ f y-f x)
    (hleft : HasDerivWithinAt f L (Iic r) r)
    (hright : HasDerivWithinAt f R (Ici r) r) : c≤L ∧ c≤R := by
  let g (x : ℝ) := f x-c*x
  have gl : HasDerivWithinAt g (L-c) (Iic r) r := by
    have hlin : HasDerivWithinAt (fun x : ℝ => c*x) c (Iic r) r := by
      simpa using (hasDerivWithinAt_id (x := r) (s := Iic r)).const_mul c
    exact hleft.sub hlin
  have gr : HasDerivWithinAt g (R-c) (Ici r) r := by
    have hlin : HasDerivWithinAt (fun x : ℝ => c*x) c (Ici r) r := by
      simpa using (hasDerivWithinAt_id (x := r) (s := Ici r)).const_mul c
    exact hright.sub hlin
  have gm : MonotoneOn g (Icc (r-ε) (r+ε)) := by
    intro x hx y hy hxy
    have h := hinc x y hx.1 hxy hy.2
    dsimp [g]
    nlinarith
  have hle : r-ε<r := by linarith
  have hre : r<r+ε := by linarith
  have acl : AccPt r (𝓟 (Icc (r-ε) r)) := by
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    apply closure_mono (show Ioo (r-ε) r ⊆ Icc (r-ε) r \ {r} from ?_) ?_
    · intro x hx
      exact ⟨⟨hx.1.le,hx.2.le⟩,by simpa using hx.2.ne⟩
    · rw [closure_Ioo hle.ne]
      exact ⟨hle.le,le_rfl⟩
  have acr : AccPt r (𝓟 (Icc r (r+ε))) := by
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    apply closure_mono (show Ioo r (r+ε) ⊆ Icc r (r+ε) \ {r} from ?_) ?_
    · intro x hx
      exact ⟨⟨hx.1.le,hx.2.le⟩,by simpa using hx.1.ne'⟩
    · rw [closure_Ioo hre.ne]
      exact ⟨le_rfl,hre.le⟩
  have hgmL : MonotoneOn g (Icc (r-ε) r) := gm.mono (by
    intro x hx; exact ⟨hx.1,le_trans hx.2 hre.le⟩)
  have hgmR : MonotoneOn g (Icc r (r+ε)) := gm.mono (by
    intro x hx; exact ⟨le_trans hle.le hx.1,hx.2⟩)
  have hgl := gl.mono (show Icc (r-ε) r ⊆ Iic r from fun _ hx => hx.2)
  have hgr := gr.mono (show Icc r (r+ε) ⊆ Ici r from fun _ hx => hx.1)
  have hL : 0≤L-c := hgl.nonneg_of_monotoneOn acl hgmL
  have hR : 0≤R-c := hgr.nonneg_of_monotoneOn acr hgmR
  constructor <;> linarith

end CVSlopeWork

namespace CVOddsDerivWork

theorem q_derivative_at_fixed (H : SeriesParallelTree) (r L : ℝ) (s : Set ℝ)
    (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval H r = r)
    (hF : HasDerivWithinAt (cv_eval H) L s r) :
    HasDerivWithinAt (cvQ H) ((L-1)/(r*(1-r))) s r := by
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hr1 : 1-r ≠ 0 := ne_of_gt (sub_pos.mpr hr.2)
  have ho : r/(1-r) ≠ 0 := div_ne_zero hr0 hr1
  have hid : HasDerivWithinAt (fun t : ℝ => t) 1 s r := hasDerivWithinAt_id r s
  have hFneg : HasDerivWithinAt (fun t : ℝ => 1-cv_eval H t) (-L) s r := by
    exact hF.const_sub 1
  have hIneg : HasDerivWithinAt (fun t : ℝ => 1-t) (-1) s r := by
    exact hid.const_sub 1
  have hA := hF.fun_div hFneg (by simpa [hfix] using hr1)
  have hB := hid.fun_div hIneg hr1
  have hQ := hA.fun_div hB ho
  apply hQ.congr_deriv
  rw [hfix]
  field_simp [hr0,hr1]
  <;> ring

end CVOddsDerivWork

theorem cv_sp_fixed_point_strict_sided_derivatives (H : SeriesParallelTree)
    (hp : 2 ≤ sp_tree_min_path_len H) (hc : 2 ≤ sp_tree_min_cut_size H) :
    ∃ r L R : ℝ, r ∈ Set.Ioo 0 1 ∧ cv_eval H r = r ∧ 1<L ∧ 1<R ∧
      HasDerivWithinAt (cv_eval H) L (Set.Iic r) r ∧
      HasDerivWithinAt (cv_eval H) R (Set.Ici r) r ∧
      (∀ t : ℝ, 0<t → t<r → cv_eval H t<t) ∧
      (∀ t : ℝ, r<t → t<1 → t<cv_eval H t) := by
  obtain ⟨r,hr0,hr1,hfix,hless,hmore⟩ := cv_negativity_hierarchical_unique_transition_sp_motifs H hp hc
  have hr : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr0,hr1⟩
  have hne : H ≠ SeriesParallelTree.leaf := by
    intro h
    subst H
    simp [sp_tree_min_path_len] at hp
  obtain ⟨L,R,C,hC,hL,hR,hLrem,hRrem⟩ := cv_sp_sided_quadratic_remainder H r hr
  obtain ⟨ε,c,he,hc0,hinc⟩ := cv_sp_normalized_odds_strong_local_increase H hne r hr
  have qL := CVOddsDerivWork.q_derivative_at_fixed H r L (Set.Iic r) hr hfix hL
  have qR := CVOddsDerivWork.q_derivative_at_fixed H r R (Set.Ici r) hr hfix hR
  obtain ⟨boundL,boundR⟩ := CVSlopeWork.sided_derivative_lower (cvQ H) r ε c _ _ he hinc qL qR
  have denom : 0<r*(1-r) := mul_pos hr0 (sub_pos.mpr hr1)
  have hpL : 0<L-1 := (div_pos_iff_of_pos_right denom).mp (lt_of_lt_of_le hc0 boundL)
  have hpR : 0<R-1 := (div_pos_iff_of_pos_right denom).mp (lt_of_lt_of_le hc0 boundR)
  exact ⟨r,L,R,hr,hfix,by linarith,by linarith,hL,hR,hless,hmore⟩
