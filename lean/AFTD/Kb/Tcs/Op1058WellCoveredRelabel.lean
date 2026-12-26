import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1058_well_covered_relabel

Topic: graphs   Node: 78825853e877

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

An adjacency-preserving and adjacency-reflecting equivalence to a well-covered graph implies well-coveredness.
-/

theorem op1058_well_covered_relabel
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (hw : simple_graph_is_well_covered H) : simple_graph_is_well_covered G := by
  classical
  have send (s : Finset V)
      (hs : Maximal (fun t : Finset V => G.IsIndepSet (t : Set _)) s) :
      Maximal (fun t : Finset W => H.IsIndepSet (t : Set _)) (s.image e) := by
    constructor
    · intro x hx y hy hne hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hs.1 ha hb (fun h => hne (congrArg e h)) ((he a b).mpr hadj)
    · intro t ht hsub
      have hi : G.IsIndepSet (↑(t.image e.symm) : Set V) := by
        intro x hx y hy hne hadj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact ht ha hb (fun h => hne (congrArg e.symm h)) (by simpa using (he _ _).mp hadj)
      have sub : s ≤ t.image e.symm := by
        intro a ha
        exact Finset.mem_image.mpr ⟨e a, hsub (Finset.mem_image_of_mem e ha), e.symm_apply_apply a⟩
      intro a ha
      exact Finset.mem_image.mpr ⟨e.symm a, hs.2 hi sub (Finset.mem_image_of_mem _ ha),
        e.apply_symm_apply a⟩
  intro s t hs ht
  simpa only [Finset.card_image_of_injective _ e.injective] using hw _ _ (send s hs) (send t ht)
