import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# support_minimal_cover_correspondence

Topic: combinatorics   Node: 9db9f284bbcc

Provenance: helper lemma. Finite support-cover reduction toward arXiv:2612.00371, Conjecture 8.2.

A finite color set minimally covers the active indices if and only if its support classes minimally cover them, every chosen color is valid, and no two chosen colors lie in the same support class.
-/

set_option maxHeartbeats 3000000

noncomputable def ts1521_color_cover {I K C : Type*} [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (X : Finset (K × C)) : Prop :=
  ∀ j ∈ J, ∃ c ∈ X, c.2 ∈ valid c.1 ∧ j ∈ support c.1

noncomputable def ts1521_index_cover {I K : Type*} [DecidableEq I] [DecidableEq K]
    (J : Finset I) (support : K → Finset I) (T : Finset K) : Prop :=
  ∀ j ∈ J, ∃ i ∈ T, j ∈ support i

lemma ts1521_color_cover_index_cover {I K C : Type*} [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (X : Finset (K × C))
    (hX : ts1521_color_cover J support valid X) : ts1521_index_cover J support (X.image Prod.fst) := by
  intro j hj
  obtain ⟨c, hc, hv, hs⟩ := hX j hj
  exact ⟨c.1, Finset.mem_image.mpr ⟨c,hc,rfl⟩, hs⟩

lemma ts1521_color_cover_of_index_cover {I K C : Type*} [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (X : Finset (K × C))
    (hvalid : ∀ c ∈ X, c.2 ∈ valid c.1)
    (hX : ts1521_index_cover J support (X.image Prod.fst)) : ts1521_color_cover J support valid X := by
  intro j hj
  obtain ⟨i, hi, hs⟩ := hX j hj
  obtain ⟨c, hc, hc0⟩ := Finset.mem_image.mp hi
  exact ⟨c, hc, hvalid c hc, by simpa [hc0] using hs⟩

theorem support_minimal_cover_correspondence {I K C : Type*} [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (X : Finset (K × C)) :
    (ts1521_color_cover J support valid X ∧ ∀ Y ⊂ X, ¬ ts1521_color_cover J support valid Y) ↔
    ((ts1521_index_cover J support (X.image Prod.fst) ∧ ∀ U ⊂ X.image Prod.fst, ¬ ts1521_index_cover J support U) ∧
       (∀ c ∈ X, c.2 ∈ valid c.1) ∧
       (∀ a ∈ X, ∀ b ∈ X, a.1 = b.1 → a = b)) := by
  classical
  constructor
  · rintro ⟨hcover, hminimal⟩
    have herase (c : K × C) (hc : c ∈ X) : ¬ ts1521_color_cover J support valid (X.erase c) :=
      hminimal _ (Finset.erase_ssubset hc)
    have hvalid : ∀ c ∈ X, c.2 ∈ valid c.1 := by
      intro c hc
      by_contra hn
      apply herase c hc
      intro j hj
      obtain ⟨d, hd, hdv, hds⟩ := hcover j hj
      have hdc : d ≠ c := by intro h; subst d; exact hn hdv
      exact ⟨d, Finset.mem_erase.mpr ⟨hdc,hd⟩, hdv,hds⟩
    have hinj : ∀ a ∈ X, ∀ b ∈ X, a.1 = b.1 → a = b := by
      intro a ha b hb hab
      by_contra hne
      apply herase a ha
      intro j hj
      obtain ⟨c, hc, hcv, hcs⟩ := hcover j hj
      by_cases hca : c = a
      · subst c
        exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne,hb⟩, hvalid b hb, by simpa [hab] using hcs⟩
      · exact ⟨c, Finset.mem_erase.mpr ⟨hca,hc⟩, hcv,hcs⟩
    refine ⟨⟨ts1521_color_cover_index_cover J support valid X hcover, ?_⟩, hvalid, hinj⟩
    intro U hU hcoverU
    let Y := X.filter (fun c => c.1 ∈ U)
    have hYsub : Y ⊂ X := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      obtain ⟨i, hi, hiU⟩ := Finset.exists_of_ssubset hU
      obtain ⟨c, hc, hci⟩ := Finset.mem_image.mp hi
      intro heq
      have hcY : c ∈ Y := by rw [heq]; exact hc
      exact hiU (by simpa [hci] using (Finset.mem_filter.mp hcY).2)
    apply hminimal Y hYsub
    apply ts1521_color_cover_of_index_cover J support valid Y
    · intro c hc
      exact hvalid c (Finset.mem_filter.mp hc).1
    · intro j hj
      obtain ⟨i, hi, his⟩ := hcoverU j hj
      have hiX : i ∈ X.image Prod.fst := hU.subset hi
      obtain ⟨c, hc, hci⟩ := Finset.mem_image.mp hiX
      refine ⟨i, Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩, hci⟩, his⟩
      simpa [hci] using hi
  · rintro ⟨⟨hcover, hminimal⟩, hvalid, hinj⟩
    refine ⟨ts1521_color_cover_of_index_cover J support valid X hvalid hcover, ?_⟩
    intro Y hYX hYcover
    have hsubset : Y.image Prod.fst ⊆ X.image Prod.fst := Finset.image_subset_image hYX.subset
    have hproper : Y.image Prod.fst ⊂ X.image Prod.fst := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsubset, ?_⟩
      obtain ⟨c, hcX, hcY⟩ := Finset.exists_of_ssubset hYX
      intro heq
      have hci : c.1 ∈ Y.image Prod.fst := by
        rw [heq]
        exact Finset.mem_image.mpr ⟨c,hcX,rfl⟩
      obtain ⟨d, hdY, hdc⟩ := Finset.mem_image.mp hci
      have hdc' : d = c := hinj d (hYX.subset hdY) c hcX hdc
      subst d
      exact hcY hdY
    exact hminimal _ hproper (ts1521_color_cover_index_cover J support valid Y hYcover)
