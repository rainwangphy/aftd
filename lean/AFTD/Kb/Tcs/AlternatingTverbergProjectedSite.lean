import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergVisibleTests
import AFTD.Kb.Tcs.AlternatingTverbergWeakSite
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# alternating_tverberg_projected_site

Topic: combinatorics   Node: eb076a0290e1

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

Suppose each proper family of assigned hulls meets. Project by weak affine tests of sum −1. If a strictly negative vector of sum −1 is outside every projected hull but possibly one after adjoining the same row to each, there is an insertion witness of the assigned length.
-/

set_option maxHeartbeats 3000000

/-- Suppose each proper family of assigned hulls meets. Project by weak affine tests of sum −1. If a strictly negative vector of sum −1 is outside every projected hull but possibly one after adjoining the same row to each, there is an insertion witness of the assigned length. -/
theorem alternating_tverberg_projected_site {d m n r : ℕ}
    (hm : d+1 ≤ m) (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (u : Fin n → Fin m) (hu : Monotone u)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
    (hs : ∀ x, ∑ i, (L i x - a i) = -1)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → a i ≤ L i (p (u k)))
    (q : Fin r → Fin d → ℝ)
    (hq : ∀ i j : Fin r, j ≠ i → q i ∈ convexHull ℝ (p '' {l | ∃ k, u k = l ∧ k.val % r = j.val}))
    (s : Fin m) (c : Fin r) (y : Fin r → ℝ) (hy : ∀ i, y i < 0) (hys : ∑ i, y i = -1)
    (hout : ∀ i : Fin r, i ≠ c →
      y ∉ convexHull ℝ ((fun l j => L j (p l) - a j) ''
        insert s {l | ∃ k, u k = l ∧ k.val % r = i.val})) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  let R : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi L
  let F (x : Fin d → ℝ) := R x - a
  let S (i : Fin r) := {l | ∃ k, u k = l ∧ k.val % r = i.val}
  let G (i : Fin r) := if i = c then S i else insert s (S i)
  have sub (i : Fin r) : S i ⊆ G i := by
    unfold G
    split
    · exact Set.Subset.rfl
    exact Set.subset_insert _ _
  have nonneg (i j : Fin r) (e : j ≠ i) : 0 ≤ F (q i) j := by
    change 0 ≤ L j (q i) - a j
    apply sub_nonneg.mpr
    apply convexHull_min (t := {x | a j ≤ L j x}) ?_
      (convex_halfSpace_ge (L j).toLinearMap.isLinear _) (hq i j e)
    rintro _ ⟨l,⟨k,rfl,hk⟩,rfl⟩
    exact hg k j hk
  have out (i : Fin r) : y ∉ convexHull ℝ ((F ∘ p) '' G i) := by
    by_cases hi : i = c
    · rw [show G i = S i from if_pos hi]
      intro h
      have hle : 0 ≤ y i := by
        apply convexHull_min (t := {z : Fin r → ℝ | 0 ≤ z i}) ?_
          (convex_halfSpace_ge (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).toLinearMap.isLinear 0) h
        rintro _ ⟨l,⟨k,rfl,hk⟩,rfl⟩
        exact sub_nonneg.mpr (hg k i hk)
      exact (hy i).not_ge hle
    rw [show G i = insert s (S i) from if_neg hi]
    exact hout i hi
  have sep (i : Fin r) := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.toFinite _).isCompact_convexHull ℝ).isClosed (out i)
  choose H b hn hb using sep
  let D (i : Fin r) := (H i).comp R
  let e (i : Fin r) := b i + H i a
  have ev (i : Fin r) (x : Fin d → ℝ) : b i < H i (F x) ↔ e i < D i x := by
    simp only [F,D,e,map_sub,ContinuousLinearMap.comp_apply,lt_sub_iff_add_lt]
  have pos (i : Fin r) (l : Fin m) (hl : l ∈ G i) : e i < D i (p l) :=
    (ev i _).mp (hb i _ (subset_convexHull ℝ _ ⟨l,hl,rfl⟩))
  have good (i j : Fin r) (h : j ≠ i) : b i ≤ H i (F (q j)) := by
    apply le_of_lt
    rw [ev]
    apply convexHull_min (t := {x | e i < D i x}) ?_
      (convex_halfSpace_gt (D i).toLinearMap.isLinear _) (hq j i h.symm)
    rintro _ ⟨l,hl,rfl⟩
    exact pos i l (sub i hl)
  refine alternating_tverberg_weak_site hm p hp u hu D e ?_ ?_ s c ?_
  · intro x
    obtain ⟨i,hi⟩ := alternating_tverberg_visible_tests (Nat.succ_le_of_lt ((Nat.zero_le c.val).trans_lt c.isLt)) (fun i => F (q i))
      (fun i => hs _) nonneg y hy hys H b hn good (F x) (hs x)
    exact ⟨i,le_of_not_gt (fun ht => hi.not_ge ((ev i x).mpr ht).le)⟩
  · intro k i hi
    exact pos i (u k) (sub i ⟨k,rfl,hi⟩)
  · intro i hi
    exact pos i s (by rw [show G i = insert s (S i) from if_neg hi]; exact Set.mem_insert _ _)
