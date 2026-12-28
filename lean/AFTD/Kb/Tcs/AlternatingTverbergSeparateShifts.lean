import AFTD.Prelude

/-!
# alternating_tverberg_separate_shifts

Topic: combinatorics   Node: 3f47dd8613c2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

If the sets wᵢqᵢ+(T−wᵢ)Kᵢ formed from compact convex sets have no common point, linear functionals summing to zero separate their product strictly from the diagonal.
-/

set_option maxHeartbeats 2800000

/-- If the sets wᵢqᵢ+(T−wᵢ)Kᵢ formed from compact convex sets have no common point, linear functionals summing to zero separate their product strictly from the diagonal. -/
theorem alternating_tverberg_separate_shifts {d r : ℕ} (hr : 2 ≤ r)
    (K : Fin r → Set (Fin d → ℝ)) (q : Fin r → Fin d → ℝ) (w : Fin r → ℝ) (T : ℝ)
    (hcv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i))
    (hgap : ¬ ∃ z : Fin d → ℝ, ∀ i, ∃ x ∈ K i, w i • q i + (T-w i) • x = z) :
    ∃ G : Fin r → (Fin d → ℝ) →L[ℝ] ℝ, (∀ x, ∑ i, G i x = 0) ∧
      ∀ y : Fin r → Fin d → ℝ, (∀ i, y i ∈ K i) →
        0 < ∑ i, (w i * G i (q i) + (T-w i) * G i (y i)) := by
  classical
  let j : Fin r := ⟨0,by omega⟩
  let D := {z : Fin r → Fin d → ℝ | ∀ i, z i = z j}
  let R (i) (x : Fin d → ℝ) := w i • q i + (T-w i) • x
  let B (i) := R i '' K i
  have cD : Convex ℝ D := by
    intro x hx y hy a b _ _ _ i
    simp only [Pi.add_apply,Pi.smul_apply,hx i,hy i]
  have clD : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) (continuous_apply _)
  have cp (i) : IsCompact (B i) := (hcomp i).image (by unfold R; fun_prop)
  have cv (i) : Convex ℝ (B i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨_,hcv i hx hy ha hb hab,?_⟩
    ext u
    simp only [R,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show b = 1-a by linarith]
    ring
  have dis : Disjoint D (Set.univ.pi B) := by
    refine Set.disjoint_left.mpr fun z hz hu => hgap ⟨z j,fun i => ?_⟩
    rw [← hz i]
    exact hu i (Set.mem_univ _)
  obtain ⟨F,u,v,low,huv,high⟩ := geometric_hahn_banach_closed_compact cD clD
    (convex_pi fun i _ => cv i) (isCompact_univ_pi cp) dis
  let G (i : Fin r) := F.comp (ContinuousLinearMap.single ℝ (fun _ : Fin r => Fin d → ℝ) i)
  have decomp (z : Fin r → Fin d → ℝ) : ∑ i, G i (z i) = F z :=
    ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin r => Fin d → ℝ) F z
  have diag (x : Fin d → ℝ) : F (fun _ => x) = 0 := by
    by_contra h
    let y : Fin r → Fin d → ℝ := fun _ => x
    have hlt := low ((u/F y) • y) (by intro i; rfl)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (show F y ≠ 0 from h)] at hlt
    exact lt_irrefl _ hlt
  refine ⟨G,fun x => (decomp (fun _ => x)).trans (diag x),?_⟩
  intro y hy
  have hlow := low (fun _ => 0) (by intro i; rfl)
  rw [diag] at hlow
  have h := hlow.trans (huv.trans (high (fun i => R i (y i))
    (fun i _ => ⟨_,hy i,rfl⟩)))
  rw [← decomp] at h
  simpa only [R,map_add,map_smul,smul_eq_mul] using h
