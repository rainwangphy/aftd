import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_dense_contraction_preserves_budget

Topic: graphs   Node: d003ccd001ec

Provenance: helper lemma.

Merging any dense set of centers preserves the strict two-edge incidence budget, and cannot increase how many centers contain any particular leaf. Internal direct edges become loops and are no longer counted.
-/

open scoped Classical
def op2092_direct_live {H : Type} [DecidableEq H] (S : Finset H) (x y : H) : ℕ :=
  if x ≠ y ∧ x ∈ S ∧ y ∈ S then 1 else 0

open scoped Classical in
theorem two_direct_dense_contraction_preserves_budget
  {H L : Type} [DecidableEq H] [DecidableEq L]
  (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) (p : H) (ps : p ∈ S)
  (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C)
  (ab : a ≠ b) (cd : c ≠ d) (many : 2 ≤ S.card)
  (global_budget : 3 * (∑ i ∈ C, (N i).card) +
    7 * op2092_direct_live C a b + 7 * op2092_direct_live C c d <
      3 * (C.biUnion N).card + 15 * (C.card - 1))
  (dense : 3 * (S.biUnion N).card + 15 * (S.card - 1) ≤
    3 * (∑ i ∈ S, (N i).card) +
      7 * op2092_direct_live S a b + 7 * op2092_direct_live S c d) :
  let C' := insert p (C \ S)
  let N' := fun i => if i = p then S.biUnion N else N i
  let m := ImmuneOne2092.imageLabel S p
  (3 * (∑ i ∈ C', (N' i).card) +
    7 * op2092_direct_live C' (m a) (m b) +
    7 * op2092_direct_live C' (m c) (m d) <
      3 * (C'.biUnion N').card + 15 * (C'.card - 1)) ∧
  (∀ l : L, (C'.filter (fun i => l ∈ N' i)).card ≤ (C.filter (fun i => l ∈ N i)).card) := by
  intro C' N' m
  have hp : p ∉ C \ S := fun h => (Finset.mem_sdiff.mp h).2 ps
  have h_direct_ab : op2092_direct_live C' (m a) (m b) + op2092_direct_live S a b = op2092_direct_live C a b := by
    dsimp [op2092_direct_live, m, ImmuneOne2092.imageLabel]
    have hpin : p ∈ C' := Finset.mem_insert_self p _
    have ha' (ha : a ∉ S) : a ∈ C' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ac, ha⟩)
    have hb' (hb : b ∉ S) : b ∈ C' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨bc, hb⟩)
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, ac, bc, ab]
    · have : p ≠ b := fun h => hb (h ▸ ps)
      simp [ha, hb, ac, bc, ab, this, hpin, hb' hb]
    · have : a ≠ p := fun h => ha (h ▸ ps)
      simp [ha, hb, ac, bc, ab, this, hpin, ha' ha]
    · simp [ha, hb, ac, bc, ab, ha' ha, hb' hb]
  have h_direct_cd : op2092_direct_live C' (m c) (m d) + op2092_direct_live S c d = op2092_direct_live C c d := by
    dsimp [op2092_direct_live, m, ImmuneOne2092.imageLabel]
    have hpin : p ∈ C' := Finset.mem_insert_self p _
    have hc' (hc : c ∉ S) : c ∈ C' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨cc, hc⟩)
    have hd' (hd : d ∉ S) : d ∈ C' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨dc, hd⟩)
    by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
    · simp [hc, hd, cc, dc, cd]
    · have : p ≠ d := fun h => hd (h ▸ ps)
      simp [hc, hd, cc, dc, cd, this, hpin, hd' hd]
    · have : c ≠ p := fun h => hc (h ▸ ps)
      simp [hc, hd, cc, dc, cd, this, hpin, hc' hc]
    · simp [hc, hd, cc, dc, cd, hc' hc, hd' hd]
  have h_biUnion : C'.biUnion N' = C.biUnion N := by
    ext l
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hl⟩
      obtain rfl | hi := Finset.mem_insert.mp hi
      · simp only [N', ↓reduceIte] at hl
        rcases Finset.mem_biUnion.mp hl with ⟨j, hj, hjl⟩
        exact ⟨j, sc hj, hjl⟩
      · have hip : i ≠ p := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ ps)
        simp only [N', if_neg hip] at hl
        exact ⟨i, (Finset.mem_sdiff.mp hi).1, hl⟩
    · rintro ⟨i, hi, hl⟩
      by_cases his : i ∈ S
      · refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
        simp only [N', ↓reduceIte]
        exact Finset.mem_biUnion.mpr ⟨i, his, hl⟩
      · refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hi, his⟩), ?_⟩
        have hip : i ≠ p := fun h => his (h ▸ ps)
        simp only [N', if_neg hip]
        exact hl
  have h_sum : ∑ i ∈ C', (N' i).card + ∑ i ∈ S, (N i).card = ∑ i ∈ C, (N i).card + (S.biUnion N).card := by
    have h1 : ∑ i ∈ C', (N' i).card = (S.biUnion N).card + ∑ i ∈ C \ S, (N i).card := by
      rw [Finset.sum_insert hp]
      simp only [N', if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hxp : x ≠ p := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ ps)
      simp only [if_neg hxp]
    have h2 : ∑ i ∈ C, (N i).card = ∑ i ∈ S, (N i).card + ∑ i ∈ C \ S, (N i).card := by
      rw [← Finset.sum_sdiff sc]
      abel
    omega
  have h_card : C'.card - 1 + (S.card - 1) = C.card - 1 := by
    have h1 : C'.card = (C \ S).card + 1 := Finset.card_insert_of_notMem hp
    have h2 : (C \ S).card + S.card = C.card := Finset.card_sdiff_add_card_eq_card sc
    omega
  refine ⟨?_, ?_⟩
  · rw [h_biUnion]
    omega
  · intro l
    have hN'sdiff : ∀ i ∈ C \ S, N' i = N i := by
      intro i hi
      have : i ≠ p := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ ps)
      simp [N', this]
    have hA : (C \ S).filter (fun i => l ∈ N' i) = (C \ S).filter (fun i => l ∈ N i) := by
      apply Finset.filter_congr
      intro i hi
      rw [hN'sdiff i hi]
    have h_split : C.filter (fun i => l ∈ N i) =
        (C \ S).filter (fun i => l ∈ N i) ∪ S.filter (fun i => l ∈ N i) := by
      rw [← Finset.filter_union, Finset.sdiff_union_of_subset sc]
    have h_disj : Disjoint ((C \ S).filter (fun i => l ∈ N i)) (S.filter (fun i => l ∈ N i)) := by
      apply Finset.disjoint_filter_filter
      exact disjoint_sdiff_self_left
    have h_card_C : (C.filter (fun i => l ∈ N i)).card =
        ((C \ S).filter (fun i => l ∈ N i)).card + (S.filter (fun i => l ∈ N i)).card := by
      rw [h_split, Finset.card_union_of_disjoint h_disj]
    by_cases hl : l ∈ S.biUnion N
    · have hNp : l ∈ N' p := by simp [N', hl]
      have h_filt_C' : C'.filter (fun i => l ∈ N' i) =
          insert p ((C \ S).filter (fun i => l ∈ N i)) := by
        change (insert p (C \ S)).filter (fun i => l ∈ N' i) = _
        rw [Finset.filter_insert, if_pos hNp, hA]
      have hp_not : p ∉ (C \ S).filter (fun i => l ∈ N i) := fun h => hp (Finset.mem_filter.mp h).1
      rw [h_filt_C', Finset.card_insert_of_notMem hp_not, h_card_C]
      rcases Finset.mem_biUnion.mp hl with ⟨j, hj, hjl⟩
      have hj_mem : j ∈ S.filter (fun i => l ∈ N i) := Finset.mem_filter.mpr ⟨hj, hjl⟩
      have : 1 ≤ (S.filter (fun i => l ∈ N i)).card := Finset.card_pos.mpr ⟨j, hj_mem⟩
      omega
    · have hNp : l ∉ N' p := by simp [N', hl]
      have h_filt_C' : C'.filter (fun i => l ∈ N' i) =
          (C \ S).filter (fun i => l ∈ N i) := by
        change (insert p (C \ S)).filter (fun i => l ∈ N' i) = _
        rw [Finset.filter_insert, if_neg hNp, hA]
      rw [h_filt_C', h_card_C]
      omega
