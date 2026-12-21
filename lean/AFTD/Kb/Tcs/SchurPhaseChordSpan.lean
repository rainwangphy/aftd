import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseChordRange
import AFTD.Kb.Tcs.SchurPhaseChordSeparation

/-!
# schur_phase_chord_span

Topic: quantum   Node: eaeb1168d6ca

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

With at least two slots the selected words span the whole image of the chord frame.
-/

set_option maxHeartbeats 1800000
open SC4043 Finset Submodule
open scoped ComplexConjugate

theorem schur_phase_chord_span {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J]
    (u : J → ℂ) :
    Submodule.span ℂ (Set.range fun a : Face J => word u (liftLabel a)) =
      LinearMap.range (frame u) := by
  let W := Submodule.span ℂ (Set.range fun a : Face J => word u (liftLabel a))
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro v ⟨a,rfl⟩
    exact ⟨code u _,code_eq u _⟩
  let V := W.comap (frame u)
  have mem (b : Bool) (s : Finset J) (h : s.card = 1 ∨ s.card = 2) :
      code u (b,s) ∈ V := by
    change frame u _ ∈ W
    rw [code_eq]
    exact Submodule.subset_span ⟨(b,⟨s,h⟩),rfl⟩
  have slotMem (i : J) : Pi.single (Sum.inr i : Input J) (1:ℂ) ∈ V := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h := V.sub_mem (mem false {i,j} (Or.inr (by simp [hj.symm]))) (mem false {j} (by simp))
    have e : code u (false,{i,j}) - code u (false,{j}) =
        Pi.single (Sum.inr i : Input J) (1:ℂ) := by
      funext x
      rcases x with b|k
      · simp [code,Pi.single_apply]
      by_cases hi : k = i
      · subst k; simp [code,twist,Pi.single_apply,hj.symm]
      · simp [code,Pi.single_apply,hi]
    rwa [← e]
  have coord (i : Input J) : Pi.single i (1:ℂ) ∈ V := by
    rcases i with b|k
    · obtain ⟨j⟩ := (inferInstance : Nonempty J)
      have e : code u (b,{j}) - twist u b j • Pi.single (Sum.inr j : Input J) (1:ℂ) =
          Pi.single (Sum.inl b : Input J) (1:ℂ) := by
        funext x
        rcases x with d|k
        · simp [code,Pi.single_apply]
        by_cases hk : k=j <;> simp [code,Pi.single_apply,hk]
      rw [← e]
      exact V.sub_mem (mem _ _ (by simp)) (V.smul_mem _ (slotMem _))
    · exact slotMem k
  rintro v ⟨x,rfl⟩
  change x ∈ V
  have d : ∑ i, x i • Pi.single i (1:ℂ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← d]
  exact V.sum_mem fun i _ => V.smul_mem _ (coord i)
