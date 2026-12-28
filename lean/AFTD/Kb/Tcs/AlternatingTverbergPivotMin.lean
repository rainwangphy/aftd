import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergStep

/-!
# alternating_tverberg_pivot_min

Topic: combinatorics   Node: 69b339b1a34f

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose the attainable evaluations and cost form an affine set, and the cost is nonnegative on its nonempty intersection with finitely many nonnegative coordinate constraints. There is a minimum at which the active constraints uniquely determine all constrained evaluations within the affine set.
-/

set_option maxHeartbeats 2800000

/-- Suppose the attainable evaluations and cost form an affine set, and the cost is nonnegative on its nonempty intersection with finitely many nonnegative coordinate constraints. There is a minimum at which the active constraints uniquely determine all constrained evaluations within the affine set. -/
theorem alternating_tverberg_pivot_min {ι E : Type} (S : Finset ι)
    (A : Set E) (v : E → ι → ℝ) (C : E → ℝ)
    (move : ∀ x ∈ A, ∀ y ∈ A, ∀ t : ℝ, ∃ z ∈ A,
      (∀ j, v z j = v x j + t*(v y j - v x j)) ∧ C z = C x + t*(C y-C x))
    (ne : ∃ x ∈ A, ∀ j ∈ S, 0 ≤ v x j)
    (low : ∀ x ∈ A, (∀ j ∈ S, 0 ≤ v x j) → 0 ≤ C x) :
    ∃ x ∈ A, (∀ j ∈ S, 0 ≤ v x j) ∧
      (∀ y ∈ A, (∀ j ∈ S, 0 ≤ v y j) → C x ≤ C y) ∧
      (∀ y ∈ A, (∀ j ∈ S, v x j = 0 → v y j = 0) → ∀ j ∈ S, v y j = v x j) := by
  classical
  let Z (x) := S.filter fun j => v x j = 0
  let rigid (x : E) := ∀ y ∈ A, Z x ⊆ Z y →
    C x = C y ∧ ∀ j ∈ S, v y j = v x j
  let V := {x | x ∈ A ∧ (∀ j ∈ S, 0 ≤ v x j) ∧ rigid x}
  have reach (u) (hu : u ∈ A) (hp : ∀ j ∈ S, 0 ≤ v u j) :
      ∃ x ∈ V, C x ≤ C u := by
    let W := {T : Finset ι | T ⊆ S ∧ ∃ x ∈ A, (∀ j ∈ S, 0 ≤ v x j) ∧ C x ≤ C u ∧ Z x = T}
    have hfin : W.Finite := S.powerset.finite_toSet.subset
      (fun _ h => Finset.mem_powerset.mpr h.1)
    obtain ⟨T,⟨_,x,hx,hv,hc,rfl⟩,hmax⟩ := hfin.exists_maximal
      ⟨Z u,Finset.filter_subset _ _,u,hu,hp,le_rfl,rfl⟩
    refine ⟨x,⟨hx,hv,?_⟩,hc⟩
    have stop (y) (hy : y ∈ A) (hz : Z x ⊆ Z y) (hcost : C y ≤ C x) :
        C x = C y ∧ ∀ j ∈ S, v x j ≤ v y j := by
      have hle (j) (hj : j ∈ S) : v x j ≤ v y j := by
        by_contra! bad
        obtain ⟨t,ht,htv,i,hi,hpos,hi0⟩ := alternating_tverberg_step S (v x)
          (fun j => v y j - v x j) hv (by
            intro l hl hlz
            have hr := (Finset.mem_filter.mp (hz (Finset.mem_filter.mpr ⟨hl,hlz⟩))).2
            simp [hr,hlz]) ⟨j,hj,sub_neg.mpr bad⟩
        obtain ⟨z,hz',ev,ec⟩ := move x hx y hy t
        have hw : Z z ∈ W := by
          refine ⟨Finset.filter_subset _ _,z,hz',?_,?_,rfl⟩
          · intro l hl
            rw [ev]
            exact htv l hl
          · rw [ec]
            exact (add_le_of_nonpos_right
              (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hcost))).trans hc
        have sub : Z x ⊆ Z z := by
          intro l hl
          obtain ⟨hlS,hl0⟩ := Finset.mem_filter.mp hl
          have hr := (Finset.mem_filter.mp (hz hl)).2
          exact Finset.mem_filter.mpr ⟨hlS,by simp [ev,hr,hl0]⟩
        have mem : i ∈ Z x := hmax hw sub (Finset.mem_filter.mpr ⟨hi,(ev i).trans hi0⟩)
        exact hpos.ne' (Finset.mem_filter.mp mem).2
      refine ⟨le_antisymm ?_ hcost,hle⟩
      by_contra! h
      let t := (C x + 1)/(C x-C y)
      have ht : 0 < t := div_pos (by linarith [low x hx hv]) (sub_pos.mpr h)
      obtain ⟨z,hz',ev,ec⟩ := move x hx y hy t
      have hpos := low z hz' (fun j hj => by
        rw [ev]
        exact add_nonneg (hv j hj) (mul_nonneg ht.le (sub_nonneg.mpr (hle j hj))))
      have he : t*(C x-C y) = C x+1 := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
      linarith
    intro y hy hz
    obtain ⟨z,hz',ev,ec⟩ := move x hx y hy (-1)
    have hz0 : Z x ⊆ Z z := by
      intro l hl
      obtain ⟨hlS,hl0⟩ := Finset.mem_filter.mp hl
      have hr := (Finset.mem_filter.mp (hz hl)).2
      exact Finset.mem_filter.mpr ⟨hlS,by simp [ev,hr,hl0]⟩
    have eq : C x = C y := by
      rcases le_total (C y) (C x) with h|h
      · exact (stop y hy hz h).1
      · have := (stop z hz' hz0 (by linarith)).1
        linarith
    refine ⟨eq,fun j hj => le_antisymm ?_ ((stop y hy hz eq.ge).2 j hj)⟩
    have := (stop z hz' hz0 (by linarith)).2 j hj
    linarith [ev j]
  have hfin : (C '' V).Finite := by
    let cost (T : Finset ι) := if h : ∃ x ∈ V, Z x = T then C h.choose else 0
    apply (S.powerset.finite_toSet.image cost).subset
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨Z x,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    have h : ∃ y ∈ V, Z y = Z x := ⟨x,hx,rfl⟩
    rw [show cost (Z x) = C h.choose from dif_pos h]
    exact (hx.2.2 _ h.choose_spec.1.1 h.choose_spec.2.ge).1.symm
  obtain ⟨u,hu,hpu⟩ := ne
  obtain ⟨w,hw,_⟩ := reach u hu hpu
  obtain ⟨t,ht,hmin⟩ := hfin.toFinset.exists_min_image id
    ⟨C w,hfin.mem_toFinset.mpr ⟨w,hw,rfl⟩⟩
  obtain ⟨x,hx,rfl⟩ := hfin.mem_toFinset.mp ht
  refine ⟨x,hx.1,hx.2.1,?_,?_⟩
  · intro y hy hpy
    obtain ⟨z,hz,hc⟩ := reach y hy hpy
    exact le_trans (hmin (C z) (hfin.mem_toFinset.mpr ⟨z,hz,rfl⟩)) hc
  · intro y hy hz
    refine (hx.2.2 _ hy ?_).2
    intro j hj
    obtain ⟨hjS,hj0⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjS,hz j hjS hj0⟩
