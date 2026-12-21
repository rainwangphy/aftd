import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordSpan
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.SchurPhaseChordRange

/-!
# schur_phase_chord_reindex

Topic: quantum   Node: f18e0b5af52d

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Reindexing the selected words by finite ordinals preserves the rank of the frame and the description of its range.
-/

set_option maxHeartbeats 1800000
open SC4043 Submodule Module

theorem schur_phase_chord_reindex {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    {n D : ℕ} (e : Fin n ≃ Row J) (g : Fin D ≃ Face J) (u : J → ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hs : LinearMap.range C.mulVecLin =
      Submodule.span ℂ (Set.range fun a i => word u (liftLabel (g a)) (e i))) :
    C.rank = 2 + Fintype.card J ∧
    ∀ v ∈ LinearMap.range C.mulVecLin, v ∘ e.symm ∈ LinearMap.range (frame u) := by
  let R : (Row J → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i => x (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ri : Function.Injective R := by
    intro x y he
    funext i
    simpa [R] using congrFun he (e.symm i)
  let W := fun a : Face J => word u (liftLabel a)
  have eq : LinearMap.range C.mulVecLin = LinearMap.range (R.comp (frame u)) := by
    rw [hs]
    change Submodule.span ℂ (Set.range ((R ∘ W) ∘ g)) = _
    rw [g.surjective.range_comp, Set.range_comp,← Submodule.map_span,LinearMap.range_comp,
      schur_phase_chord_span]
  have inj : Function.Injective (R.comp (frame u)) := fun _ _ h => frame_inj u (ri h)
  constructor
  · rw [Matrix.rank,eq,LinearMap.finrank_range_of_inj inj,finrank_pi]
    simp [Input]
  rw [eq]
  rintro _ ⟨x,rfl⟩
  refine ⟨x,?_⟩
  funext j
  simp [R]
