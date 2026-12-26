import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileWeightedFamily
import AFTD.Kb.Tcs.ColoringProfileWeightedDerivative
import AFTD.Kb.Tcs.ColoringProfileDisjointMass
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_exists_radius

Topic: information   Node: 166c517d624d

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

For any family of rows on a nonempty alphabet, the signed independence polynomial of the covered graph has a first positive zero with strict positivity to its left.
-/

namespace AlphRoots
open Finset
set_option maxHeartbeats 1200000
lemma first {q : ℕ} (hq : 0 < q) (F : Finset (Finset (Fin q))) :
    ∃ r, IsGraphIndepRadius (coloring_profile_covered_graph F) r ∧
      ∃ W : Finset (Fin q) → ℝ, W ∅ = 1 ∧ W Finset.univ = 0 ∧ (∀ A, 0 ≤ W A) ∧
        (∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
          W (insert x A) = W A - r * W (A \ (F.filter (fun I => x ∈ I)).biUnion id)) ∧
        ∀ A, W A ≤ Real.exp (-((A.card : ℝ)*r)) := by
  classical
  let N (x : Fin q) := insert x ((F.filter (fun I => x ∈ I)).biUnion id)
  have hs (x y) : x ∈ N y ↔ y ∈ N x := by
    simp only [N, mem_insert, mem_biUnion, mem_filter, id_eq]
    grind
  have hr (x) : x ∈ N x := mem_insert_self ..
  let L : Finset (Fin q) := univ
  let p : Fin q → ℝ := fun _ => 1
  have hp : ∀ x ∈ L, 0 ≤ p x := fun _ _ => zero_le_one
  obtain ⟨V,hem,recV⟩ := coloring_profile_weighted_family L N p hs
  have rec' (T : Finset (Fin q)) (x) (hx : x ∉ T) (s : ℝ) :
      V (insert x T) s = V T s - s * V (T \ (F.filter (fun I => x ∈ I)).biUnion id) s := by
    have eq : T \ N x = T \ (F.filter (fun I => x ∈ I)).biUnion id := by
      ext y
      simp only [N,mem_sdiff,mem_insert]
      grind
    rw [recV _ (subset_univ _) x (mem_univ _) hx, eq]
    simp [p]
  let G := coloring_profile_covered_graph F
  letI : DecidableRel G.Adj := Classical.decRel _
  have ev (s : ℝ) : V L s = (graph_indep_poly G).eval (-s) := by
    obtain ⟨W, hw, he, hrec⟩ := coloring_profile_indep_recurrence F s
    have eq (T) : V T s = W T := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
        · rw [hem,he]
        have lt := erase_ssubset hx
        have lt' : T.erase x \ (F.filter (fun I => x ∈ I)).biUnion id ⊂ T :=
          Finset.ssubset_of_subset_of_ssubset sdiff_subset lt
        rw [← insert_erase hx,rec' _ _ (notMem_erase x T), hrec _ _ (notMem_erase x T),
          ih _ lt, ih _ lt']
    exact (eq L).trans hw
  have hv0 (T) : V T 0 = 1 := by
    induction T using Finset.induction_on with
    | empty => exact hem _
    | @insert x T hx ih => rw [rec' T x hx,ih]; ring
  have hne : L.powerset.Nonempty := ⟨L,mem_powerset.mpr (Subset.refl _)⟩
  let f := fun s : ℝ => L.powerset.inf' hne (fun T => V T s)
  have hc : Continuous f := Continuous.finset_inf'_apply (f := V) hne
    (fun T ht => continuous_iff_continuousAt.mpr (fun s =>
      (coloring_profile_weighted_derivative hs hr hem recV T (mem_powerset.mp ht) s).continuousAt))
  have h0 : f 0 = 1 := by
    obtain ⟨T,_,he⟩ := exists_mem_eq_inf' hne (fun T => V T 0)
    exact he.trans (hv0 T)
  have h1 : f 1 ≤ 0 := by
    let x : Fin q := ⟨0,hq⟩
    have m : insert x ∅ ∈ L.powerset := mem_powerset.mpr (subset_univ _)
    refine (inf'_le (fun T => V T 1) m).trans ?_
    rw [rec' _ _ (notMem_empty _), empty_sdiff, hem]
    norm_num
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h1,by linarith⟩)
  have hcp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ {s | f s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨b,hb,hmin⟩ := hcp.exists_isLeast ⟨a,ha,he⟩
  have hbn : f b = 0 := hb.2
  have hb0 : 0 < b := hb.1.1.lt_of_ne (by intro e; rw [← e,h0] at hbn; exact one_ne_zero hbn)
  have hn (T) (ht : T ⊆ L) : 0 ≤ V T b :=
    hbn.symm.le.trans (inf'_le (fun U => V U b) (mem_powerset.mpr ht))
  obtain ⟨T,ht,heq⟩ := exists_mem_eq_inf' hne (fun T => V T b)
  have hTb : V T b = 0 := heq.symm.trans hbn
  have full : V L b = 0 :=
    le_antisymm ((ColoringMass.shrinking hp recV hb0.le hn (Subset.refl L)
      (mem_powerset.mp ht)).trans_eq hTb) (hn L (Subset.refl _))
  refine ⟨b,⟨hb0,(ev b).symm.trans full,?_⟩,fun A => V A b,hem _,full,
    fun A => hn A (subset_univ _),fun A x hx => rec' A x hx b,?_⟩
  · intro z hz hzb
    change 0 < (graph_indep_poly G).eval (-z)
    rw [← ev]
    apply lt_of_lt_of_le _ (show f z ≤ V L z from
      inf'_le (fun U => V U z) (mem_powerset.mpr (Subset.refl L)))
    by_contra! hh
    obtain ⟨d,hd,hed⟩ := intermediate_value_Icc' hz hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f z) (f 0) from ⟨hh,by linarith⟩)
    exact (hd.2.trans_lt hzb).not_ge (hmin ⟨⟨hd.1,hd.2.trans (hzb.le.trans hb.1.2)⟩,hed⟩)
  · intro A
    simpa [p,neg_mul] using ColoringMass.upper hp hem recV hb0.le hn A (subset_univ _)
end AlphRoots

theorem coloring_profile_exists_radius {q : ℕ} (hq : 0 < q) (F : Finset (Finset (Fin q))) :
    ∃ r, IsGraphIndepRadius (coloring_profile_covered_graph F) r := by
  obtain ⟨r,h,_⟩ := AlphRoots.first hq F
  exact ⟨r,h⟩
