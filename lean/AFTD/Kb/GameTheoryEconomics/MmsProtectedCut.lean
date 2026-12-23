import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono

/-!
# mms_protected_cut

Topic: fair_division   Node: a95600364267

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Given d classes for each type, a type i, an occupied set X and a reserve U, ask for r wins off both sets and k−r more off X. If this fails, either there are l wins in X or r is positive and there are j wins in X ∪ U, provided k+l and r+j are at most d+1. Wins in either pool may be marked to avoid any set disjoint from that pool.
-/

private theorem mms_copies {α ι : Type} [DecidableEq α] {d : ℕ}
    {W : ι → Finset α → Prop} {U M : Finset α} {i : ι} {f : Fin d → Finset α} {I : Finset (Fin d)}
    (hd : Pairwise (fun j k => Disjoint (f j) (f k))) (hw : ∀ j ∈ I, W i (f j))
    (hm : ∀ j ∈ I, f j ⊆ M) {b : Bool} (hu : b = true → Disjoint M U) :
    mms_pack_slots W U M (List.replicate I.card (i,b)) := by
  induction I using Finset.induction_on generalizing M with
  | empty => simp [mms_pack_slots]
  | @insert j J hn ih =>
    rw [Finset.card_insert_of_notMem hn, List.replicate_succ]
    have hj := hm j (Finset.mem_insert_self _ _)
    refine ⟨f j, hj, hw j (Finset.mem_insert_self _ _), fun e => Disjoint.mono_left hj (hu e), ?_⟩
    apply ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)) _ (fun e =>
      Disjoint.mono_left Finset.sdiff_subset (hu e))
    intro k hk x hx
    exact Finset.mem_sdiff.mpr ⟨hm k (Finset.mem_insert_of_mem hk) hx, fun h =>
      Finset.disjoint_left.mp (hd (show k ≠ j from fun e => hn (e ▸ hk))) hx h⟩

theorem mms_protected_cut {α ι : Type} [DecidableEq α] {d : ℕ}
    {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α} [Fintype α] (h : mms_cut_blocks W C) (i : ι) (X U : Finset α)
    (k r l j : ℕ) (hl : k + l ≤ d + 1) (hj : r + j ≤ d + 1) :
    mms_pack_slots W U (Finset.univ \ X)
      (List.replicate r (i,true) ++ List.replicate (k-r) (i,false)) ∨
    (∀ (V : Finset α) (b : Bool), (b = true → Disjoint X V) →
      mms_pack_slots W V X (List.replicate l (i,b))) ∨
    (0 < r ∧ ∀ (V : Finset α) (b : Bool), (b = true → Disjoint (X ∪ U) V) →
      mms_pack_slots W V (X ∪ U) (List.replicate j (i,b))) := by
  classical
  let I := fun Y : Finset α => Finset.univ.filter (fun z => W i (C i z \ Y))
  have inside (Y : Finset α) (m a : ℕ) (ha : m + a ≤ d + 1) (hm : (I Y).card < m)
      (V : Finset α) (b : Bool) (hv : b = true → Disjoint Y V) :
      mms_pack_slots W V Y (List.replicate a (i,b)) := by
    have hcard : a ≤ (Finset.univ \ I Y).card := by
      have hle := Finset.le_card_sdiff (I Y) Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq hcard
    rw [← hc]
    refine mms_copies (f := fun z => C i z ∩ Y) ?_ ?_ (fun _ _ => Finset.inter_subset_right) hv
    · intro z w hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ((h i).1 hne)
    · intro z hz
      apply ((h i).2 z Y).resolve_right
      exact fun hw => (Finset.mem_sdiff.mp (hJ hz)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
  by_cases hx : (I X).card < k
  · exact Or.inr (Or.inl (inside X k l hl hx))
  by_cases hu : (I (X ∪ U)).card < r
  · exact Or.inr (Or.inr ⟨by omega, inside (X ∪ U) r j hj hu⟩)
  left
  obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq (le_of_not_gt hu)
  obtain ⟨B,hB,hb⟩ := Finset.exists_subset_card_eq (show k-r ≤ (I X \ A).card by
    have := Finset.le_card_sdiff A (I X)
    omega)
  let Y := A.biUnion fun z => C i z \ (X ∪ U)
  have hy : Y ⊆ Finset.univ \ X := by
    intro x he
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hh =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hh)⟩
  have hu' : Disjoint Y U := by
    apply Finset.disjoint_left.mpr
    intro x he he'
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ he')
  have hd (Z : Finset α) : Pairwise (fun z w => Disjoint (C i z \ Z) (C i w \ Z)) :=
    fun _ _ hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset ((h i).1 hne)
  have p : mms_pack_slots W U Y (List.replicate r (i,true)) := by
    rw [← ha]
    exact mms_copies (hd (X ∪ U)) (fun z hz => (Finset.mem_filter.mp (hA hz)).2)
      (fun z hz _ he => Finset.mem_biUnion.mpr ⟨z,hz,he⟩) (fun _ => hu')
  have q : mms_pack_slots W U ((Finset.univ \ X) \ Y) (List.replicate (k-r) (i,false)) := by
    rw [← hb]
    refine mms_copies (hd X)
      (fun z hz => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hB hz)).1).2) ?_ (by simp)
    intro z hz x he
    obtain ⟨hxz,hn⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩, ?_⟩
    intro hh
    obtain ⟨w,hw,hew⟩ := Finset.mem_biUnion.mp hh
    have hne : z ≠ w := fun e => (Finset.mem_sdiff.mp (hB hz)).2 (e ▸ hw)
    exact Finset.disjoint_left.mp ((h i).1 hne) hxz (Finset.mem_sdiff.mp hew).1
  exact mms_pack_slots_mono (mms_pack_slots_append p q Finset.disjoint_sdiff)
    (Finset.union_subset hy Finset.sdiff_subset) (Finset.Subset.refl _)
