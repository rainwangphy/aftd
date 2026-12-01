import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# finite_face_collapse_restrict_to_vertices

Topic: combinatorics   Node: 6f45fa2da6f2

Provenance: helper lemma. Induced subcomplex step toward the lower bound in https://arxiv.org/html/2611.20820v1, Section 3

Restricting a finite downward-closed face family to a vertex set preserves any collapse to the void family using faces of size at most d.
-/

theorem finite_face_collapse_restrict_to_vertices {V : Type*} [DecidableEq V] (d : ℕ) (K : Finset (Finset V)) (W : Finset V) (hdown : ∀ σ ∈ K, ∀ τ, τ ⊆ σ → τ ∈ K) (hcollapse : Relation.ReflTransGen (finite_face_elementary_collapse d) K ∅) : Relation.ReflTransGen (finite_face_elementary_collapse d) (K.filter (fun σ => σ ⊆ W)) ∅ := by
  classical
  induction hcollapse using Relation.ReflTransGen.head_induction_on with
  | refl => simpa using (Relation.ReflTransGen.refl (r := finite_face_elementary_collapse d) (a := ∅))
  | @head A B hs hc ih =>
    obtain ⟨σ,hσ,hcard,⟨τ,hτ,hστ,hmax⟩,rfl⟩ := hs
    have hdown' : ∀ η ∈ A.filter (fun F => ¬ σ ⊆ F), ∀ ξ, ξ ⊆ η →
        ξ ∈ A.filter (fun F => ¬ σ ⊆ F) := by
      intro η hη ξ hξη
      obtain ⟨hA,hn⟩ := Finset.mem_filter.mp hη
      exact Finset.mem_filter.mpr ⟨hdown η hA ξ hξη, fun h => hn (h.trans hξη)⟩
    have htail := ih hdown'
    by_cases hw : σ ⊆ W
    · apply Relation.ReflTransGen.head _ htail
      refine ⟨σ, Finset.mem_filter.mpr ⟨hσ,hw⟩, hcard, ?_, ?_⟩
      · refine ⟨τ ∩ W, Finset.mem_filter.mpr ⟨hdown τ hτ _ Finset.inter_subset_left, Finset.inter_subset_right⟩,
          Finset.subset_inter hστ hw, ?_⟩
        intro η hη hση
        obtain ⟨hη,hW⟩ := Finset.mem_filter.mp hη
        exact Finset.subset_inter (hmax η hη hση) hW
      · ext η
        simp [and_assoc, and_left_comm, and_comm]
    · have he : (A.filter (fun F => ¬ σ ⊆ F)).filter (fun F => F ⊆ W) =
          A.filter (fun F => F ⊆ W) := by
        ext η
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun he => hw (he.trans h.2)⟩,h.2⟩⟩
      rwa [he] at htail
