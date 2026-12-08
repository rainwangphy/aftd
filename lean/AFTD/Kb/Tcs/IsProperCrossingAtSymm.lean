import AFTD.Prelude
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# is_proper_crossing_at_symm

Topic: graphs   Node: e5e64f927b2c

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

Proper crossing is symmetric: if IsProperCrossingAt A B p then IsProperCrossingAt B A p.
-/

theorem is_proper_crossing_at_symm {A B : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hc : IsProperCrossingAt A B p) : IsProperCrossingAt B A p := by
  obtain ⟨h, hp, h0, ht, hA, hB⟩ := hc
  have hsrc : (h.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph).source = h.source := by
    simp
  refine ⟨h.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]; exact hp
  · simp [h0]
  · ext ⟨x, y⟩
    simp [ht, and_comm]
  · rw [hsrc, OpenPartialHomeomorph.coe_trans, Set.image_comp, hB]
    ext ⟨x, y⟩
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_prodComm, Set.mem_image,
      Set.mem_setOf_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩; exact ⟨hb, ha⟩
    · rintro ⟨hx, hy⟩; exact ⟨y, x, ⟨hy, hx⟩, rfl, rfl⟩
  · rw [hsrc, OpenPartialHomeomorph.coe_trans, Set.image_comp, hA]
    ext ⟨x, y⟩
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_prodComm, Set.mem_image,
      Set.mem_setOf_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩; exact ⟨hb, ha⟩
    · rintro ⟨hx, hy⟩; exact ⟨y, x, ⟨hy, hx⟩, rfl, rfl⟩
