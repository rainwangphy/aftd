import AFTD.Prelude

/-!
# finite_matching_force_slots

Topic: graphs   Node: dc59bd64c143

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For two relations R and F on a finite type, suppose each position y can be prescribed by F for at most one index. If, whenever i prescribes y and j can occupy y while i can occupy z under R, the exchange placing i at y and j at z is also allowed by R, any perfect R matching can be changed to a perfect R matching satisfying each nonempty prescription.
-/

theorem finite_matching_force_slots {ι : Type*} [Fintype ι] (R F : ι → ι → Prop)
    (one : ∀ i j y, F i y → F j y → i = j)
    (swap : ∀ i j y z, F i y → R j y → R i z → R i y ∧ R j z)
    (h : ∃ e : Equiv.Perm ι, ∀ i, R i (e i)) :
    ∃ e : Equiv.Perm ι, (∀ i, R i (e i)) ∧ ∀ i, (∃ y, F i y) → F i (e i) := by
  classical
  let good := Finset.univ.filter fun e : Equiv.Perm ι => ∀ i, R i (e i)
  let hit (e : Equiv.Perm ι) := Finset.univ.filter fun i => F i (e i)
  obtain ⟨e₀, he₀⟩ := h
  have hn : good.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image good (fun f => (hit f).card) hn
  have hr := (Finset.mem_filter.mp he).2
  refine ⟨e, hr, ?_⟩
  rintro i ⟨y, hy⟩
  by_contra hmiss
  let j := e.symm y
  have hej : e j = y := e.apply_symm_apply _
  have hij : i ≠ j := by
    intro heq
    apply hmiss
    rw [show e i = y from (congrArg e heq).trans hej]
    exact hy
  have hno : ¬F j (e j) := fun hj => hij (one i j y hy (hej ▸ hj))
  have hs := swap i j (e j) (e i) (by rwa [hej]) (hr j) (hr i)
  let g := (Equiv.swap i j).trans e
  have gi : g i = e j := by simp [g]
  have gj : g j = e i := by simp [g]
  have gk (k : ι) (ki : k ≠ i) (kj : k ≠ j) : g k = e k := by
    exact congrArg e (Equiv.swap_apply_of_ne_of_ne ki kj)
  have hg : g ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro k
    by_cases hki : k = i
    · rw [hki, gi]
      exact hs.1
    by_cases hkj : k = j
    · rw [hkj, gj]
      exact hs.2
    rw [gk k hki hkj]
    exact hr k
  have hlt : hit e ⊂ hit g := by
    constructor
    · intro k hk
      have hfk := (Finset.mem_filter.mp hk).2
      have hki : k ≠ i := by rintro rfl; exact hmiss hfk
      have hkj : k ≠ j := by rintro rfl; exact hno hfk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [gk k hki hkj]⟩
    · intro hsub
      have hmem : i ∈ hit g := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [gi, hej]⟩
      exact hmiss (Finset.mem_filter.mp (hsub hmem)).2
  exact (not_le_of_gt (Finset.card_lt_card hlt)) (hmax g hg)
