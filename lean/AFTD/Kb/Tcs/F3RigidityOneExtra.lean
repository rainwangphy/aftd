import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3DefectSum
import AFTD.Kb.Tcs.F3LineCountSplit
import AFTD.Kb.Tcs.F3DenseCoset
import AFTD.Kb.Tcs.F3CosetGap
import AFTD.Kb.Tcs.F3Defect

/-!
# f3_rigidity_one_extra

Topic: combinatorics   Node: 52f6fd47aef2

Provenance: original. Related work: arXiv:2612.49715, Conjecture 1.1. Theorem 1.2 and Corollary 1.3 treat sizes through 27. Section 6 describes the remaining dimension question for sizes 28 through 81.

For natural numbers n and d with d ≥ 3, take a finite set S of size 3^d+1 in the space of functions from Fin n to ZMod 3. If 3^d times (3^d−1) is at most six times f3_line_count S, then six times f3_line_count S equals 3^d times (3^d−1), and there are an additive subgroup H of that space of cardinality 3^d and a point a such that z+a belongs to S for every z in H.
-/

open Classical in
theorem f3_rigidity_one_extra {n d : ℕ} (S : Finset (Fin n → ZMod 3)) (hd : 3 ≤ d)
    (hs : S.card = 3^d + 1) (hl : 3^d * (3^d-1) ≤ 6 * f3_line_count S) :
    6 * f3_line_count S = 3^d * (3^d-1) ∧
      ∃ H : AddSubgroup (Fin n → ZMod 3), ∃ a : Fin n → ZMod 3,
        Nat.card H = 3^d ∧ ∀ z ∈ H, z+a ∈ S := by
  classical
  obtain ⟨H,a,hH,hh⟩ := f3_dense_coset S hd hs hl
  let A := S.filter (fun x => x-a ∈ H)
  let K := (H : Set (Fin n → ZMod 3)).toFinset
  have hK : K.card = Nat.card H := (Nat.card_eq_card_toFinset (H : Set (Fin n → ZMod 3))).symm
  have hsub : A ⊆ S := Finset.filter_subset _ _
  have htr : A.image (fun x => x-a) ⊆ K := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hcard : (A.image (fun x => x-a)).card = A.card :=
    Finset.card_image_of_injective _ (by intro x y e; exact sub_left_inj.mp e)
  have hca := Finset.card_le_card htr
  rw [hcard,hK] at hca
  have hclosed : ∀ x ∈ A, ∀ y ∈ A, -(x+y) ∈ S → -(x+y) ∈ A := by
    intro x hx y hy hz
    refine Finset.mem_filter.mpr ⟨hz,?_⟩
    have e : -(x+y)-a = -((x-a)+(y-a)) := by
      funext i
      exact (show ∀ u v w : ZMod 3, -(u+v)-w = -((u-w)+(v-w)) by decide) (x i) (y i) (a i)
    rw [e]
    exact H.neg_mem (H.add_mem (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have hsum := f3_defect_sum A
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  change S.card + 12 < 2 * A.card at hh
  obtain ⟨heq,hline⟩ := f3_coset_gap (show A.card + (S \ A).card = 3^d + 1 by omega)
    (hca.trans hH) (by omega) (by omega : 6*f3_line_count A+A.card ≤ A.card*A.card)
    (f3_line_count_split hsub hclosed) hl
  have hh' : Nat.card H = 3^d := by omega
  refine ⟨hline,H,a,hh',?_⟩
  have he : A.image (fun x => x-a) = K :=
    Finset.eq_of_subset_of_card_le htr (by rw [hcard,hK,hh',heq])
  intro z hz
  have hmem : z ∈ K := Set.mem_toFinset.mpr hz
  rw [← he] at hmem
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
  rw [sub_add_cancel]
  exact hsub hx
