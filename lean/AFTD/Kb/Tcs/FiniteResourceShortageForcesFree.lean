import AFTD.Prelude

/-!
# finite_resource_shortage_forces_free

Topic: combinatorics   Node: 4e2147b9ba91

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; matching route for witnessed up-steps.

Let prior requests P have assigned resources f(v), with every assignment satisfying relation E. If a finite resource set T omits f(b) and has more elements than the other requests that could use some resource in T, then some resource in T is unassigned. Injectivity of f is not needed.
-/

open Classical in
theorem finite_resource_shortage_forces_free {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α → β) (E : α → β → Prop) (b : α) (T : Finset β)
    (hno : f b ∉ T) (hmatch : ∀ v ∈ P, E v (f v))
    (hsmall : ((P.erase b).filter (fun v => ∃ j ∈ T, E v j)).card < T.card) :
    ∃ j ∈ T, ∀ v ∈ P, f v ≠ j := by
  classical
  by_contra! bad
  let O := (P.erase b).filter (fun v => ∃ j ∈ T, E v j)
  have sub : T ⊆ O.image f := by
    intro j hj
    obtain ⟨v,hv,eq⟩ := bad j hj
    have vb : v ≠ b := by
      rintro rfl
      exact hno (eq ▸ hj)
    apply Finset.mem_image.mpr
    refine ⟨v,?_,eq⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨vb,hv⟩,j,hj,?_⟩
    rw [←eq]
    exact hmatch v hv
  have count : T.card ≤ O.card := (Finset.card_le_card sub).trans Finset.card_image_le
  change O.card < T.card at hsmall
  omega
