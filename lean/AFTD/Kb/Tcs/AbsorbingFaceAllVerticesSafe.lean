import AFTD.Prelude
import AFTD.Kb.Tcs.FaceSubcube
import AFTD.Kb.Tcs.IsFaceAbsorbing
import AFTD.Kb.Tcs.IsSafeForFace
import AFTD.Kb.Tcs.IsAuso

/-!
# absorbing_face_all_vertices_safe

Topic: combinatorics   Node: 66908e1c8838

Provenance: formalization of a published result. Source: arXiv:2612.31706 Lemma 3.2

If $f$ is an absorbing face of an acyclic unique sink orientation $\Psi$ on the $d$-dimensional hypercube, then every vertex $v \notin F(f)$ is safe for $f$ in $\Psi$.
-/

/-- Every vertex outside an absorbing face of an AUSO is safe for that face. -/
theorem absorbing_face_all_vertices_safe {d : ℕ} (Ψ : (Fin d → Bool) → (Fin d → Bool))
    (hΨ : is_auso d Ψ) (f : Fin d → Option Bool) (hf : is_face_absorbing f Ψ) :
    ∀ v ∉ face_subcube f, is_safe_for_face f Ψ v := by
  intro v hv_out
  classical
  let g : Fin d → Option Bool := fun i =>
    match f i with
    | none => some (v i)
    | some b => if v i = b then some b else none
  let u : Fin d → Bool := fun i =>
    match f i with
    | none => v i
    | some b => b
  have hv_g : v ∈ face_subcube g := by
    intro i b hgi
    cases hfi : f i with
    | none =>
        simp [g, hfi] at hgi
        exact hgi
    | some c =>
        by_cases hvc : v i = c
        · simp [g, hfi, hvc] at hgi
          exact hvc.trans hgi
        · simp [g, hfi, hvc] at hgi
  have hu_f : u ∈ face_subcube f := by
    intro i b hfi
    simp [u, hfi]
  have hu_g : u ∈ face_subcube g := by
    intro i b hgi
    cases hfi : f i with
    | none =>
        simp [g, u, hfi] at hgi ⊢
        exact hgi
    | some c =>
        by_cases hvc : v i = c
        · simp [g, u, hfi, hvc] at hgi ⊢
          exact hgi
        · simp [g, u, hfi, hvc] at hgi
  have hu_sink : ∀ i, g i = none → Ψ u i = false := by
    intro i hgi
    have hfi : f i ≠ none := by
      intro hn
      simp [g, hn] at hgi
    exact hf u hu_f i hfi
  rcases hΨ.2.1 g with ⟨w, hw, huniq⟩
  have hw_f : w ∈ face_subcube f := by
    have hu_eq_w : u = w := huniq u ⟨hu_g, hu_sink⟩
    rw [← hu_eq_w]
    exact hu_f
  have hex : ∃ i, g i = none ∧ Ψ v i = true := by
    by_contra hno
    have hno' : ∀ i, g i = none → Ψ v i ≠ true := by
      intro i hi h
      exact hno ⟨i, hi, h⟩
    have hv_sink : ∀ i, g i = none → Ψ v i = false := by
      intro i hgi
      cases h : Ψ v i with
      | false => rfl
      | true => exact False.elim (hno' i hgi h)
    have hv_eq_w : v = w := huniq v ⟨hv_g, hv_sink⟩
    apply hv_out
    rw [hv_eq_w]
    exact hw_f
  rcases hex with ⟨i, hgi, hpsi⟩
  cases hfi : f i with
  | none => simp [g, hfi] at hgi
  | some b =>
      by_cases hveq : v i = b
      · simp [g, hfi, hveq] at hgi
      · exact ⟨hv_out, i, b, hfi, hveq, hpsi⟩
