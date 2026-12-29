import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEndpointReduction
import AFTD.Kb.Tcs.AlternatingTverbergKernelDirection
import AFTD.Kb.Tcs.OrderTypeHomogeneousZeros
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace

/-!
# alternating_tverberg_endpoint_rank

Topic: combinatorics   Node: 8cd48933392a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Rank obstruction for the reduced assignment in the insertion criterion.

In dimension d=2D, suppose a strict separation has spanning grants in every color and each proper family of granted hulls meets. Retain row sets Qᵢ as in the endpoint reduction, so each discarded grant is followed cyclically by D+1 retained grants with intervening failures under every weak separation. Then the sum of min(d,|Qᵢ|) over the colors is at least (r−1)(d+1).
-/

open scoped Fin.CommRing
set_option maxHeartbeats 2400000

/-- In dimension d=2D, suppose a strict separation has spanning grants in every color and each proper family of granted hulls meets. Retain row sets Qᵢ as in the endpoint reduction, so each discarded grant is followed cyclically by D+1 retained grants with intervening failures under every weak separation. Then the sum of min(d,|Qᵢ|) over the colors is at least (r−1)(d+1). -/
theorem alternating_tverberg_endpoint_rank {D m r : ℕ} [NeZero m]
    (p : Fin m → Fin (2*D) → ℝ) (hp : is_order_type_homogeneous (2*D) m p)
    (P : Fin m → Fin r → Prop) (Q : Fin r → Finset (Fin m))
    (span : ∀ i, ∃ f : Fin (2*D+1) ↪o Fin m, ∀ j, P (f j) i)
    (sub : ∀ j i, j ∈ Q i → P j i)
    (L : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, ∑ i, (L i x - b i) < 0)
    (hmin : ∀ i, ∃ x, ∀ l, l ≠ i → x ∈ convexHull ℝ (p '' {j | P j l}))
    (hs : ∀ j i, P j i → b i < L i (p j))
    (blocks : ∀ j i, P j i → j ∉ Q i → ∃ v : Fin (D+1) → Fin m,
      (∀ k, v k + j ∈ Q i) ∧
      ∀ (G : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ),
      (∀ x, ∑ l, (G l x - c l) < 0) → (∀ h l, P h l → c l ≤ G l (p h)) →
      ∀ k l, k < l → ∃ t, v k < t ∧ t < v l ∧ G i (p (t+j)) < c i) :
    r*(2*D+1) ≤ (∑ i, min (Q i).card (2*D)) + (2*D+1) := by
  classical
  let A : Set (Finset (Fin m × Fin r)) := {S |
    ∃ (F : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ),
      (∀ x, (∑ i, (F i x - a i)) < 0) ∧
      (∀ j i, j ∈ Q i → a i ≤ F i (p j)) ∧ (∀ z ∈ S, z.1 ∈ Q z.2 ∧ F z.2 (p z.1) = a z.2)}
  have hh : A.Nonempty := ⟨∅,L,b,he,(fun j i h => (hs _ _ (sub _ _ h)).le),by simp⟩
  obtain ⟨S,⟨F,a,hf,hg',hz⟩,hmax⟩ := (Set.toFinite A).exists_maximal hh
  have full := alternating_tverberg_endpoint_reduction p hp P (fun j i => j ∈ Q i)
    sub L b he hs blocks F a hf hg'
  have size : r*(2*D+1) ≤ S.card+(2*D+1) := by
    by_contra! hbad
    obtain ⟨G,c,hG,hc,z,hqz,hz'⟩ :=
      alternating_tverberg_kernel_direction p hp P span S hbad
    let f (v : Fin m × Fin r) := F v.2 (p v.1) - a v.2
    let g (v : Fin m × Fin r) := G v.2 (p v.1) - c v.2
    let B := Finset.univ.filter (fun v : Fin m × Fin r => v.1 ∈ Q v.2 ∧ g v ≠ 0)
    have hB : B.Nonempty := by
      by_contra empty
      let t := (-f z - 1) / g z
      let F' (i) := F i + t • G i
      let a' (i) := a i + t*c i
      have ev (i) x : F' i x - a' i = (F i x - a i) + t*(G i x - c i) := by
        simp [F',a']
        ring
      have total x : ∑ i, (F' i x - a' i) < 0 := by
        simp_rw [ev]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hG,mul_zero,add_zero]
        exact hf x
      have ok (j i) (h : j ∈ Q i) : a' i ≤ F' i (p j) := by
        have eq : G i (p j) = c i := by
          by_contra hne
          exact empty ⟨(j,i),Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,h,sub_ne_zero.mpr hne⟩⟩
        rw [← sub_nonneg,ev,eq,sub_self,mul_zero,add_zero]
        exact sub_nonneg.mpr (hg' j i h)
      have h := sub_nonneg.mpr (alternating_tverberg_endpoint_reduction p hp P
        (fun j i => j ∈ Q i) sub L b he hs blocks F' a' total ok _ _ hqz)
      rw [ev] at h
      change 0 ≤ f z + t * g z at h
      have eq : t * g z = -f z - 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hz')
      rw [eq] at h
      linarith
    have extend (v : Fin m × Fin r) (hqv : v.1 ∈ Q v.2) (hv : g v ≠ 0) (t : ℝ)
        (ht : f v + t*g v = 0)
        (hpos : ∀ u : Fin m × Fin r, u.1 ∈ Q u.2 → 0 ≤ f u + t*g u) : False := by
      let F' (i) := F i + t • G i
      let a' (i) := a i + t*c i
      have eval (i) x : F' i x - a' i = (F i x - a i) + t*(G i x - c i) := by
        simp [F',a']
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

    obtain ⟨v,hv,hmin⟩ := B.exists_min_image (fun w => |f w|/|g w|) hB
    obtain ⟨hqv,hv'⟩ := (Finset.mem_filter.mp hv).2
    refine extend v hqv hv' (-f v / g v) (by rw [div_mul_cancel₀ _ hv']; ring) ?_
    intro w hw
    have hfw : 0 ≤ f w := sub_nonneg.mpr (hg' _ _ hw)
    by_cases hgw : g w = 0
    · simpa [hgw] using hfw
    have heq := (le_div_iff₀ (abs_pos.mpr hgw)).mp
      (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hgw⟩))
    rw [abs_of_nonneg hfw] at heq
    have habs : |(-f v/g v)*g w| ≤ f w := by rwa [abs_mul,abs_div,abs_neg]
    linarith [(abs_le.mp habs).1]
  let col (i : Fin r) := Finset.univ.filter fun j => (j,i) ∈ S
  let Z (i) := Finset.univ.filter fun j => F i (p j) = a i
  have hle (i) : (Z i).card ≤ 2*D := by
    apply order_type_homogeneous_zeros p hp
    obtain ⟨x,hx⟩ := hmin i
    refine ⟨x,fun h => ?_⟩
    apply (hf x).not_ge
    refine Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_
    by_cases hj : j = i
    · subst j
      exact h.ge
    refine convexHull_min (t := {y | a j ≤ F j y}) ?_
      (convex_halfSpace_ge (F j).toLinearMap.isLinear _) (hx j hj)
    rintro _ ⟨l,hl,rfl⟩
    exact full _ _ hl
  have hsub (i) : col i ⊆ Z i := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hz (j,i) (Finset.mem_filter.mp hj).2).2⟩
  have hsum : S.card = ∑ i, (col i).card := by
    calc
      _ = ∑ z : Fin m × Fin r, if z ∈ S then (1 : ℕ) else 0 := by simp
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [col]
  rw [hsum] at size
  apply size.trans
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  refine le_min (Finset.card_le_card ?_) ((Finset.card_le_card (hsub i)).trans (hle i))
  intro j hj
  exact (hz (j,i) (Finset.mem_filter.mp hj).2).1
