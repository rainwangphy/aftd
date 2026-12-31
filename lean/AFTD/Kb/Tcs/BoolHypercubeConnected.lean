import AFTD.Prelude

/-!
# bool_hypercube_connected

Topic: learning   Node: 39eb80acf357

Provenance: helper lemma. arXiv:2612.41877, proof of Theorem 4.1

A subset D of Boolean functions on a finite domain X that is closed under single-coordinate bit flips is either empty or the entire hypercube (all of X → Bool).
-/

open scoped Classical in
/-- A subset of the Boolean hypercube on a finite type closed under single-coordinate flips is empty or univ. -/
theorem bool_hypercube_connected {X : Type*} [Fintype X] (D : Set (X → Bool))
    (h_flip : ∀ (v : X → Bool) (y : X), v ∈ D → (fun x => if x = y then !v x else v x) ∈ D) :
    D = ∅ ∨ D = Set.univ := by
  by_cases hD : D = ∅
  · left; exact hD
  · right
    rw [Set.eq_univ_iff_forall]
    intro w
    obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∈ D := Set.nonempty_iff_ne_empty.mpr hD
    let g : Finset X → (X → Bool) := fun s x => if x ∈ s then w x else v0 x
    have h_all : ∀ s : Finset X, g s ∈ D := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : g ∅ = v0 := by
          ext x
          simp [g]
        rw [this]
        exact hv0
      | insert y s hy ih =>
        by_cases hwy : w y = v0 y
        · have h_eq : g (insert y s) = g s := by
            ext x
            by_cases hx : x = y
            · subst hx; simp [g, hy, hwy]
            · simp [g, hx]
          rw [h_eq]
          exact ih
        · have h_not : w y = !v0 y := by
            cases h1 : w y <;> cases h2 : v0 y
            · rw [h1, h2] at hwy; contradiction
            · rfl
            · rfl
            · rw [h1, h2] at hwy; contradiction
          have h_eq : g (insert y s) = (fun x => if x = y then !g s x else g s x) := by
            ext x
            by_cases hx : x = y
            · subst hx; simp [g, hy, h_not]
            · simp [g, hx]
          rw [h_eq]
          exact h_flip (g s) y ih
    have : g Finset.univ = w := by
      ext x
      simp [g]
    rw [← this]
    exact h_all Finset.univ
