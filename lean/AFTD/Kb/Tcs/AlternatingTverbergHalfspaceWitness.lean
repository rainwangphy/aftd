import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_halfspace_witness

Topic: combinatorics   Node: 7e371113c09b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

When the alternating guarantee fails for r ≥ 2, some homogeneous sequence and at most t erased indices admit open affine halfspaces, one containing the surviving points of each corresponding residue class, with empty total intersection.
-/

set_option maxHeartbeats 1200000

/-- When the alternating guarantee fails for r ≥ 2, some homogeneous sequence and at most t erased indices admit open affine halfspaces, one containing the surviving points of each corresponding residue class, with empty total intersection. -/
theorem alternating_tverberg_halfspace_witness {d n r t : ℕ} (hr : 2 ≤ r)
    (h : ¬ alternating_tverberg_tolerant d r t n) :
    ∃ (p : Fin n → Fin d → ℝ) (Y : Finset (Fin n))
      (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      is_order_type_homogeneous d n p ∧ Y.card ≤ t ∧
      (∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i) ∧
      ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → k ∉ Y → b i < L i (p k) := by
  classical
  unfold alternating_tverberg_tolerant at h
  obtain ⟨p, hp⟩ := not_forall.mp h
  obtain ⟨hom, h⟩ := Classical.not_imp.mp hp
  obtain ⟨Y, hY⟩ := not_forall.mp h
  obtain ⟨hc, hempty⟩ := Classical.not_imp.mp hY
  let A (i : Fin r) := p '' {k : Fin n | k.val % r = i.val ∧ k ∉ Y}
  let K (i : Fin r) := convexHull ℝ (A i)
  have mem (k : Fin n) (i : Fin r) (hi : k.val % r = i.val) (hk : k ∉ Y) :
      p k ∈ K i := subset_convexHull ℝ (A i) ⟨k, ⟨hi, hk⟩, rfl⟩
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
    have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    let b (i : Fin r) := L i (x i) - (v-u) / (r : ℝ)
    refine ⟨p, Y, L, b, hom, hc, ?_, ?_⟩
    · intro y
      by_contra! hbad
      have hsum : ∑ i, b i ≤ ∑ i, L i y := Finset.sum_le_sum fun i _ => (hbad i).le
      have hdiag : ∑ i, L i y < u :=
        (decomp (fun _ => y)).trans_lt (low _ (by intro i; rfl))
      have hprod : v < F x := high x (fun i _ => hx i)
      have hb : ∑ i, b i = F x - (v-u) := by
        unfold b
        rw [Finset.sum_sub_distrib, decomp, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr'.ne']
      rw [hb] at hsum
      linarith
    · intro k i hi hk
      exact (sub_lt_self _ (div_pos (sub_pos.mpr huv) hr')).trans_le
        (hmin i (mem k i hi hk))
  · obtain ⟨j, hj⟩ := not_forall.mp hn
    refine ⟨p, Y, fun _ => 0, fun i => if i = j then 0 else -1, hom, hc, ?_, ?_⟩
    · intro x
      exact ⟨j, by simp⟩
    · intro k i hi hk
      have hne : i ≠ j := by
        rintro rfl
        exact hj ⟨p k, mem k i hi hk⟩
      simp [hne]
