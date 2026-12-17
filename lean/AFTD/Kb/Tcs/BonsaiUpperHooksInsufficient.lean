import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment

/-!
# bonsai_upper_hooks_insufficient

Topic: combinatorics   Node: 5e8db96f2378

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 and Corollary 7.7. Counterexample only to discarding hooks below half the order in the unrestricted setting.

On Fin 6 there exist two inclusive ancestor orders with equal hook moments for every natural m from 3 to 6, different hook moments for m = 2, and no permutation preserving and reflecting the ancestor relation between them.
-/

private def bonsai_six_a (a b : Fin 6) : Prop :=
  a = 0 ∨ a = b ∨ (a = 3 ∧ 4 ≤ b) ∨ (a = 4 ∧ b = 5)

private def bonsai_six_b (a b : Fin 6) : Prop :=
  a = 0 ∨ a = b ∨ (a = 3 ∧ 4 ≤ b) ∨ (a = 1 ∧ b = 2)

private instance bonsai_six_da : DecidableRel bonsai_six_a :=
  fun a b => by unfold bonsai_six_a; infer_instance

private instance bonsai_six_db : DecidableRel bonsai_six_b :=
  fun a b => by unfold bonsai_six_b; infer_instance

private theorem bonsai_hook_filter {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] (m : ℕ) :
    bonsai_hook_moment A m =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun u => ∀ v ∈ S, A u v)).card : ℚ) /
        ((Finset.univ.filter (fun u => ∃ v ∈ S, A u v)).card : ℚ) := by
  unfold bonsai_hook_moment
  refine Finset.sum_congr rfl ?_
  intro S _
  have hi : {u | ∀ v ∈ S, A u v} =
      ((Finset.univ.filter (fun u => ∀ v ∈ S, A u v)) : Set (Fin n)) := by ext; simp
  have hu : {u | ∃ v ∈ S, A u v} =
      ((Finset.univ.filter (fun u => ∃ v ∈ S, A u v)) : Set (Fin n)) := by ext; simp
  rw [hi,hu,Set.ncard_coe_finset,Set.ncard_coe_finset]

theorem bonsai_upper_hooks_insufficient :
    ∃ A B : Fin 6 → Fin 6 → Prop, is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      (∀ m : ℕ, 3 ≤ m → m ≤ 6 → bonsai_hook_moment A m = bonsai_hook_moment B m) ∧
      bonsai_hook_moment A 2 ≠ bonsai_hook_moment B 2 ∧
      ¬ ∃ e : Equiv.Perm (Fin 6), ∀ x y, A x y ↔ B (e x) (e y) := by
  refine ⟨bonsai_six_a,bonsai_six_b,?_,?_,?_,?_,?_⟩
  · unfold is_bonsai_ancestor_order
    refine ⟨?_,?_,?_,⟨0,?_⟩,?_⟩ <;> decide +kernel
  · unfold is_bonsai_ancestor_order
    refine ⟨?_,?_,?_,⟨0,?_⟩,?_⟩ <;> decide +kernel
  · intro m hm hm'
    rw [bonsai_hook_filter, bonsai_hook_filter]
    interval_cases m <;> decide +kernel
  · rw [bonsai_hook_filter, bonsai_hook_filter]
    decide +kernel
  · rintro ⟨e,he⟩
    have no : ∀ a b c d : Fin 6, a ≠ b → b ≠ c → c ≠ d →
        bonsai_six_b a b → bonsai_six_b b c → ¬ bonsai_six_b c d := by
      unfold bonsai_six_b
      decide +kernel
    exact no (e 0) (e 3) (e 4) (e 5) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      ((he _ _).mp (by decide)) ((he _ _).mp (by decide)) ((he _ _).mp (by decide))
