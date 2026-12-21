import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalPositiveRange

/-!
# schur_phase_positive_atom

Topic: quantum   Node: b894eb9aec2a

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Each vector with positive coefficient in a finite sum of nonnegatively weighted outer products belongs to the range of the sum.
-/

set_option maxHeartbeats 1800000
open Finset

theorem schur_phase_positive_atom {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {M : Type} [Fintype M] (w : M → ℝ) (v : M → Fin n → ℂ)
    (hw : ∀ m, 0 ≤ w m)
    (he : ∀ i j, (∑ m, (w m:ℂ) * (v m i * star (v m j))) = C i j) :
    ∀ m, 0 < w m → v m ∈ LinearMap.range C.mulVecLin := by
  classical
  let S := {m // 0 < w m}
  let e := (Fintype.equivFin S).symm
  let p := fun i => w (e i).val
  let V := fun i => v (e i).val
  have h := (schur_toroidal_positive_range p (fun i => (e i).property) V).2
  have ce : (∑ i, (p i:ℂ) • Matrix.vecMulVec (V i) (star (V i))) = C := by
    ext i j : 1
    rw [Matrix.sum_apply,← he]
    let f := fun m => (w m:ℂ) * (v m i * star (v m j))
    change (∑ l, f (e l).val) = ∑ m, f m
    rw [e.sum_comp (fun a : S => f a.val)]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun m => 0 < w m) f]
    have hz : (∑ m : {m // ¬ 0 < w m}, f m.val) = 0 := by
      apply sum_eq_zero
      intro a _
      have h0 := le_antisymm (le_of_not_gt a.property) (hw a.val)
      simp [f,h0]
    rw [hz,add_zero]
  rw [ce] at h
  intro m hm
  rw [h]
  exact Submodule.subset_span ⟨e.symm ⟨m,hm⟩,by simp [V]⟩
