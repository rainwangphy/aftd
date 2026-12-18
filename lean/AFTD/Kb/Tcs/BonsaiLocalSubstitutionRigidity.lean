import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.BonsaiLocalHookRecovery
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_local_substitution_rigidity

Topic: combinatorics   Node: 14f9edcbd820

Provenance: original. Related work: OP-3598. Partial form of arXiv:2612.18870 Conjecture 6.9 in the hook formulation of Corollary 7.7, beyond the checks in Section 8. Uses the complete-polynomial method of arXiv:2302.08394 Theorem 9 after recovering an unweighted forest from scalar moments. Experiments 66130 and 66131.

Suppose two rooted ancestor orders on n vertices differ only by replacing a nonempty forest of d vertices grafted at a single site. The outside ancestor rows are identical, no vertex inside is an ancestor of one outside, and each outside vertex sees all or none of the forest. For M a positive common multiple of 1 through d−1, assume n>2d and n≥d+M·choose(d,⌊d/2⌋). Equality of the highest d hook moments forces an isomorphism fixing the whole exterior pointwise.
-/

theorem bonsai_local_substitution_rigidity {n M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U : Finset (Fin n)} (hd : U.Nonempty) (hn : 2 * U.card < n)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i < U.card → i ∣ M)
    (hb : U.card + M * U.card.choose (U.card / 2) ≤ n)
    (out : ∀ x, x ∉ U → ∀ y, A x y ↔ B x y)
    (down : ∀ x ∈ U, ∀ y, A x y ∨ B x y → y ∈ U)
    (same : ∀ x, x ∉ U → ∀ u ∈ U, ∀ v ∈ U, A x u ↔ A x v)
    (he : ∀ i : ℕ, i < U.card → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∃ e : Equiv.Perm (Fin n), (∀ x, x ∉ U → e x = x) ∧
      ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  have rows := bonsai_local_hook_recovery hA hB hd hn hm hl hb out down same he
  obtain ⟨f,hf,af⟩ := bonsai_forest_rows_injective hA hB rfl rows
  let g := fun x => if x ∈ U then f x else x
  have a (x : Fin n) (hx : x ∈ U) : g x = f x := if_pos hx
  have b (x : Fin n) (hx : x ∉ U) : g x = x := if_neg hx
  have e (x y : Fin n) : A x y ↔ B (g x) (g y) := by
    by_cases u : x ∈ U
    · rw [a x u]
      by_cases v : y ∈ U
      · rw [a _ v]; exact af x u y v
      · rw [b _ v]
        exact iff_of_false (fun p => v (down _ u y (.inl p)))
          (fun p => v (down _ (hf.mapsTo u) y (.inr p)))
    · rw [b x u,← out x u]
      by_cases v : y ∈ U
      · rw [a y v]
        exact same _ u _ v _ (hf.mapsTo v)
      · rw [b _ v]
  have gi : Function.Injective g := by
    intro x y eq
    exact hA.2.1 _ _ ((e x y).mpr (by rw [eq]; exact hB.1 _))
      ((e y x).mpr (by rw [eq]; exact hB.1 _))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi),b,e⟩
