import AFTD.Prelude

/-!
# alternating_tverberg_weak_tests

Topic: combinatorics   Node: a0aaa000ab7b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

If open affine halfspaces with empty common intersection contain prescribed entries on a finite array of points, there are affine tests with strictly negative sum everywhere and nonnegative values at the prescribed entries.
-/

set_option maxHeartbeats 1600000

/-- If open affine halfspaces with empty common intersection contain prescribed entries on a finite array of points, there are affine tests with strictly negative sum everywhere and nonnegative values at the prescribed entries. -/
theorem alternating_tverberg_weak_tests {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (P : Fin m → Fin r → Prop)
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ a i)
    (hg : ∀ j i, P j i → a i < D i (p j)) :
    ∃ (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      (∀ x, (∑ i, (L i x - b i)) < 0) ∧ ∀ j i, P j i → b i ≤ L i (p j) := by
  classical
  let A (i : Fin r) := p '' {k : Fin m | P k i}
  let K (i : Fin r) := convexHull ℝ (A i)
  have mem (j : Fin m) (i : Fin r) (hi : P j i) :
      p j ∈ K i := subset_convexHull ℝ (A i) ⟨j,hi,rfl⟩
  have hempty : ¬∃ x, x ∈ ⋂ i, K i := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := he x
    apply not_lt.mpr hi
    have hc : Convex ℝ {z | a i < D i z} :=
      convex_halfSpace_gt (D i).toLinearMap.isLinear (a i)
    refine convexHull_min ?_ hc (Set.mem_iInter.mp hx i)
    rintro _ ⟨j,hj,rfl⟩
    exact hg j i hj
  by_cases hn : ∀ i, (K i).Nonempty
  · let j : Fin r := ⟨0, by omega⟩
    let D := {z : Fin r → Fin d → ℝ | ∀ i, z i = z j}
    have dcv : Convex ℝ D := by
      intro x hx y hy a b _ _ _ i
      simp only [Pi.add_apply, Pi.smul_apply, hx i, hy i]
    have dcl : IsClosed D := by
      unfold D
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (continuous_apply i) (continuous_apply j)
    have kcp (i : Fin r) : IsCompact (K i) :=
      ((Set.toFinite _).image p).isCompact_convexHull ℝ
    have pcv : Convex ℝ (Set.univ.pi K) :=
      convex_pi fun i _ => convex_convexHull ℝ (A i)
    have dis : Disjoint D (Set.univ.pi K) := by
      refine Set.disjoint_left.mpr fun z hz hk => hempty ⟨z j, Set.mem_iInter.mpr ?_⟩
      intro i
      exact hz i ▸ hk i (Set.mem_univ i)
    obtain ⟨F, u, v, low, huv, high⟩ :=
      geometric_hahn_banach_closed_compact dcv dcl pcv (isCompact_univ_pi kcp) dis
    let L (i : Fin r) := F.comp (ContinuousLinearMap.single ℝ (fun _ : Fin r => Fin d → ℝ) i)
    have decomp (z : Fin r → Fin d → ℝ) : ∑ i, L i (z i) = F z :=
      ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin r => Fin d → ℝ) F z
    choose x hx hmin using fun i => (kcp i).exists_isMinOn (hn i) (L i).continuous.continuousOn
    refine ⟨L,fun i => L i (x i),?_,fun j i h => hmin i (mem j i h)⟩
    intro y
    rw [Finset.sum_sub_distrib,sub_neg,decomp x]
    have hdiag : ∑ i, L i y < u :=
      (decomp (fun _ => y)).trans_lt (low _ (by intro i; rfl))
    exact hdiag.trans (huv.trans (high x (fun i _ => hx i)))
  · obtain ⟨j,hj⟩ := not_forall.mp hn
    refine ⟨fun _ => 0,fun i => if i = j then 1 else 0,?_,?_⟩
    · intro x
      simp
    · intro k i h
      have hne : i ≠ j := by
        rintro rfl
        exact hj ⟨p k,mem k i h⟩
      simp [hne]
