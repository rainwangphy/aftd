import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhasePositiveAtom
import AFTD.Kb.Tcs.SchurPhaseChordFace
import AFTD.Kb.Tcs.SchurPhaseTensorTransfer
import AFTD.Kb.Tcs.SchurPhaseChordRange
import AFTD.Kb.Tcs.SchurPhaseChordSeparation
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.SchurPhaseChordMoments

/-!
# schur_phase_chord_support

Topic: quantum   Node: 16fa58e268a1

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Assume a weighted sum of the singleton and pair projectors and a range contained in the reindexed frame. Every positive atom of every phase decomposition is proportional to a selected word.
-/

set_option maxHeartbeats 1800000
open Finset SC4043
open scoped ComplexConjugate

theorem schur_phase_chord_support {J : Type} [Fintype J] [DecidableEq J] {n D : ℕ}
    (e : Fin n ≃ Row J) (g : Fin D ≃ Face J)
    (u : J → ℂ) (hu : ∀ j, ‖u j‖=1)
    (ht : ∀ i j, i ≠ j → u i * conj (u j) ≠ u j * conj (u i))
    (C : Matrix (Fin n) (Fin n) ℂ) (q : ℝ)
    (hr : ∀ v ∈ LinearMap.range C.mulVecLin, v ∘ e.symm ∈ LinearMap.range (frame u))
    (avg : ∀ i j, C i j = (q:ℂ) * ∑ a, word u (liftLabel (g a)) (e i) *
        star (word u (liftLabel (g a)) (e j)))
    (M : Type) [Fintype M] (w : M → ℝ) (v : M → Fin n → ℂ)
    (hw : ∀ m, 0 ≤ w m) (_hs : ∑ m, w m = 1) (hv : ∀ m x, ‖v m x‖ = 1)
    (he : ∀ i j, (∑ m, (w m:ℂ) * (v m i * star (v m j))) = C i j) :
    ∀ m, 0 < w m → ∃ a, ∀ j, v m j =
      v m (e.symm anchor) * word u (liftLabel (g a)) (e j) := by
  have labelled (m : M) : ∃ d : Label J, 0 < w m → ∀ i : Row J,
      v m (e.symm i) = v m (e.symm anchor) * word u d i := by
    by_cases hp : 0 < w m
    · obtain ⟨d,hd⟩ := (schur_phase_chord_range u hu (v m ∘ e.symm)
        (fun i => hv m _)).mp (hr _ (schur_phase_positive_atom C w v hw he m hp))
      exact ⟨d,fun _ => hd⟩
    · exact ⟨(false,∅),fun h => (hp h).elim⟩
  choose d hd using labelled
  let W := fun a => word u (liftLabel (g a))
  have equal (i j : Row J) :
      (∑ m, (w m:ℂ) * (word u (d m) i * star (word u (d m) j))) =
      ∑ a, (q:ℂ) * (W a i * star (W a j)) := by
    rw [← mul_sum]
    unfold W
    have h := (he (e.symm i) (e.symm j)).trans (avg _ _)
    rw [e.apply_symm_apply,e.apply_symm_apply] at h
    rw [← h]
    apply sum_congr rfl
    intro m _
    rcases (hw m).eq_or_lt with hz|hp
    · simp [← hz]
    rw [hd m hp i,hd m hp j,star_mul]
    have h1 : v m (e.symm anchor) * star (v m (e.symm anchor)) = 1 :=
      (SC2303.phase _).mp (hv _ _)
    linear_combination -(w m:ℂ) * word u (d m) i * star (word u (d m) j) * h1
  obtain ⟨K,hK⟩ := (schur_phase_chord_face u hu ht).1
  have zero : ∑ m, (w m:ℂ) * penalty (d m) = 0 := by
    simp_rw [← hK]
    rw [← SC4043.eval_sum K (fun m => (w m:ℂ)) (fun m => word u (d m))]
    simp_rw [equal]
    rw [SC4043.eval_sum]
    unfold W
    simp_rw [hK,cost_zero]
    simp
  have zr : ∑ m, w m * (((d m).2.card:ℝ)-1) * (((d m).2.card:ℝ)-2) = 0 := by
    apply Complex.ofReal_injective
    simpa [penalty,mul_assoc] using zero
  intro m hp
  have zm := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    show 0 ≤ w a * (((d a).2.card:ℝ)-1) * (((d a).2.card:ℝ)-2) by
      rw [mul_assoc]; exact mul_nonneg (hw a) (cost_ge _))).mp zr m (mem_univ m)
  rw [mul_assoc] at zm
  have sz : (d m).2.card = 1 ∨ (d m).2.card = 2 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp zm).resolve_left hp.ne') with h|h
    · left; exact_mod_cast sub_eq_zero.mp h
    · right; exact_mod_cast sub_eq_zero.mp h
  refine ⟨g.symm ((d m).1,⟨(d m).2,sz⟩),fun j => ?_⟩
  rw [g.apply_symm_apply]
  simpa [liftLabel] using hd m hp (e j)
