import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergVisibleFlip

/-!
# alternating_tverberg_visible_family

Topic: combinatorics   Node: 9382e87529b2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

In the square case d+1, any simultaneous family of replacements passing the prescribed witnesses and strictly negative at a common point of the closed nonpositive region can be normalized to sum to −1 by positive scalings.
-/

set_option maxHeartbeats 3000000

/-- In the square case d+1, any simultaneous family of replacements passing the prescribed witnesses and strictly negative at a common point of the closed nonpositive region can be normalized to sum to −1 by positive scalings. -/
theorem alternating_tverberg_visible_family {d : ℕ}
    (L : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin (d+1) → ℝ)
    (hs : ∀ x, (∑ i, (L i x - b i)) = -1)
    (q : Fin (d+1) → Fin d → ℝ) (hq : ∀ i j, j ≠ i → b j ≤ L j (q i))
    (y : Fin d → ℝ) (hy : ∀ i, L i y ≤ b i)
    (G : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (u : Fin (d+1) → ℝ)
    (hG : ∀ i j, j ≠ i → u j ≤ G j (q i)) (hneg : ∀ i, G i y < u i) :
    ∃ w : Fin (d+1) → ℝ, (∀ i, 0 < w i) ∧
      ∀ x, (∑ i, w i * (G i x - u i)) = -1 := by
  classical
  let F (S : Finset (Fin (d+1))) i := if i ∈ S then G i else L i
  let a (S : Finset (Fin (d+1))) i := if i ∈ S then u i else b i
  have step (S : Finset (Fin (d+1))) :
      ∃ v : Fin (d+1) → ℝ, (∀ i, 0 < v i) ∧
        ∀ x, (∑ i, v i * (F S i x - a S i)) = -1 := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,fun _ => one_pos,?_⟩
      simpa [F,a] using hs
    | @insert i S hi ih =>
      obtain ⟨v,hv,hf⟩ := ih
      let T (j) := v j • F S j
      let c (j) := v j * a S j
      have he (j x) : T j x - c j = v j * (F S j x - a S j) := by
        simp [T,c,mul_sub]
      have ht : ∀ x, (∑ j, (T j x - c j)) = -1 := by
        intro x
        simp_rw [he]
        exact hf x
      have hp (j l) (hne : l ≠ j) : c l ≤ T l (q j) := by
        rw [← sub_nonneg,he]
        apply mul_nonneg (hv _).le
        unfold F a
        split
        · exact sub_nonneg.mpr (hG j l hne)
        exact sub_nonneg.mpr (hq j l hne)
      have hm (l) : T l y ≤ c l := by
        rw [← sub_nonpos,he]
        apply mul_nonpos_of_nonneg_of_nonpos (hv _).le
        unfold F a
        split
        · exact sub_nonpos.mpr (hneg l).le
        exact sub_nonpos.mpr (hy l)
      obtain ⟨w,hw,hw'⟩ := alternating_tverberg_visible_flip T c ht q hp y hm i
        (G i) (u i) (fun j hj => hG j i hj.symm) (hneg i)
      refine ⟨fun j => if j = i then w j else w j * v j, fun j => ?_,fun x => ?_⟩
      · dsimp only
        split
        · exact hw _
        exact mul_pos (hw _) (hv _)
      · rw [← hw' x]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : j = i
        · subst j
          simp [F,a]
        simp only [if_neg e,he,mul_assoc]
        simp [F,a,e]
  simpa [F,a] using step Finset.univ
