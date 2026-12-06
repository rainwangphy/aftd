import AFTD.Prelude
import AFTD.Kb.Tcs.IsSunflower

/-!
# isSunflower_image_union

Topic: information   Node: 5a26c486ebb9

Provenance: helper lemma. scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:271

If G is a sunflower with kernel K, and S₀ is a finite set disjoint from every member of G, then the family obtained by taking the union of each member of G with S₀ is a sunflower with kernel K ∪ S₀, and its cardinality equals that of G.
-/

/-- Adding a fixed set disjoint from every member of a sunflower produces a sunflower with the expanded kernel and preserves cardinality. -/
theorem isSunflower_image_union {α : Type*} [DecidableEq α] {G : Finset (Finset α)} {K S₀ : Finset α} (hG : IsSunflower G K) (hdisj : ∀ A ∈ G, Disjoint A S₀) : IsSunflower (G.image (fun A => A ∪ S₀)) (K ∪ S₀) ∧ (G.image (fun A => A ∪ S₀)).card = G.card := by
  obtain ⟨hsub, hinter⟩ := hG
  have hinj : Set.InjOn (fun A => A ∪ S₀) ↑G := by
    intro A hA B hB hAB
    have hAB' : A ∪ S₀ = B ∪ S₀ := hAB
    ext x
    constructor
    · intro hx
      have hxS : x ∉ S₀ := (Finset.disjoint_left.1 (hdisj A hA)) hx
      have hmem : x ∈ B ∪ S₀ := by rw [← hAB']; exact Finset.mem_union.2 (Or.inl hx)
      rcases Finset.mem_union.1 hmem with h | h
      · exact h
      · exact absurd h hxS
    · intro hx
      have hxS : x ∉ S₀ := (Finset.disjoint_left.1 (hdisj B hB)) hx
      have hmem : x ∈ A ∪ S₀ := by rw [hAB']; exact Finset.mem_union.2 (Or.inl hx)
      rcases Finset.mem_union.1 hmem with h | h
      · exact h
      · exact absurd h hxS
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    exact Finset.union_subset_union (hsub A' hA') (subset_refl S₀)
  · intro A hA B hB hne
    rw [Finset.mem_image] at hA hB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    have hne' : A' ≠ B' := fun h => hne (by rw [h])
    rw [← Finset.inter_union_distrib_right, hinter A' hA' B' hB' hne']
