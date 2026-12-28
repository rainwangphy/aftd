import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergKernelDirection
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_many_tight

Topic: combinatorics   Node: 3b9a014ea47d

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose r affine functions with pointwise negative sum are nonnegative at prescribed cells on a homogeneous sequence. Track a superset of the prescribed cells containing at least d+1 rows in each column. One can arrange at least (r−1)(d+1) tracked equalities while retaining the inequalities.
-/

set_option maxHeartbeats 1600000

/-- Suppose r affine functions with pointwise negative sum are nonnegative at prescribed cells on a homogeneous sequence. Track a superset of the prescribed cells containing at least d+1 rows in each column. One can arrange at least (r−1)(d+1) tracked equalities while retaining the inequalities. -/
theorem alternating_tverberg_many_tight {d m r : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P Q : Fin m → Fin r → Prop) (hpq : ∀ j i, P j i → Q j i)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, Q (f j) i)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, (∑ i, (L i x - b i)) < 0)
    (hg : ∀ j i, P j i → b i ≤ L i (p j)) :
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
      (S : Finset (Fin m × Fin r)),
      (∀ x, (∑ i, (F i x - a i)) < 0) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ z ∈ S, Q z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧ r*(d+1) ≤ S.card+(d+1) := by
  classical
  let A : Set (Finset (Fin m × Fin r)) := {S |
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ),
      (∀ x, (∑ i, (F i x - a i)) < 0) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧ (∀ z ∈ S, Q z.1 z.2 ∧ F z.2 (p z.1) = a z.2)}
  have hh : A.Nonempty := ⟨∅,L,b,he,hg,by simp⟩
  obtain ⟨S,⟨F,a,hf,hg',hz⟩,hmax⟩ := (Set.toFinite A).exists_maximal hh
  refine ⟨F,a,S,hf,hg',hz,?_⟩
  by_contra! hbad
  obtain ⟨G,c,hG,hc,z,hqz,hz'⟩ := alternating_tverberg_kernel_direction p hp Q hq S hbad
  let f (v : Fin m × Fin r) := F v.2 (p v.1) - a v.2
  let g (v : Fin m × Fin r) := G v.2 (p v.1) - c v.2
  have extend (v : Fin m × Fin r) (hqv : Q v.1 v.2) (hv : g v ≠ 0) (t : ℝ)
      (ht : f v + t*g v = 0)
      (hpos : ∀ u : Fin m × Fin r, P u.1 u.2 → 0 ≤ f u + t*g u) : False := by
    let F' (i) := F i + t • G i
    let a' (i) := a i + t*c i
    have eval (i) x : F' i x - a' i = (F i x - a i) + t*(G i x - c i) := by
      simp only [F',a',ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    have hi : insert v S ∈ A := by
      refine ⟨F',a',?_,?_,?_⟩
      · intro x
        simp_rw [eval]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hG,mul_zero,add_zero]
        exact hf x
      · intro j i h
        rw [← sub_nonneg,eval]
        exact hpos (j,i) h
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl|h
        · refine ⟨hqv,?_⟩
          rw [← sub_eq_zero,eval]
          exact ht
        · refine ⟨(hz w h).1,?_⟩
          rw [← sub_eq_zero,eval,(hz w h).2,hc w h]
          ring
    have hmem := (hmax hi (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _)
    exact hv (sub_eq_zero.mpr (hc v hmem))

  let B := Finset.univ.filter (fun v : Fin m × Fin r => Q v.1 v.2 ∧ g v ≠ 0)
  have hB : B.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqz,sub_ne_zero.mpr hz'⟩⟩
  obtain ⟨v,hv,hmin⟩ := B.exists_min_image (fun w => |f w|/|g w|) hB
  obtain ⟨hqv,hv'⟩ := (Finset.mem_filter.mp hv).2
  refine extend v hqv hv' (-f v / g v) (by rw [div_mul_cancel₀ _ hv']; ring) ?_
  intro w hw
  have hfw : 0 ≤ f w := sub_nonneg.mpr (hg' _ _ hw)
  by_cases hgw : g w = 0
  · simpa [hgw] using hfw
  have heq := (le_div_iff₀ (abs_pos.mpr hgw)).mp
    (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpq _ _ hw,hgw⟩))
  rw [abs_of_nonneg hfw] at heq
  have habs : |(-f v/g v)*g w| ≤ f w := by rwa [abs_mul,abs_div,abs_neg]
  linarith [(abs_le.mp habs).1]
