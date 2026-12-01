import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidPresenceGreedy
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog

/-!
# matroid_presence_greedy_minimal

Topic: algorithms   Node: 08f04af86588

Provenance: helper lemma. Correctness and cost of greedy presence pruning for hidden-class coverage.

For an upward-closed predicate P, a correct Boolean P oracle, an initial P set A, and any list covering A, the greedy presence program returns an inclusion-minimal P subset of A and uses exactly one query per list entry.
-/

theorem matroid_presence_greedy_minimal_aux
    {α : Type} [DecidableEq α] (P : Finset α → Prop)
    (mono : ∀ A B, A ⊆ B → P A → P B)
    (σ : Finset α → Bool) (correct : ∀ A, σ A = true ↔ P A)
    (xs : List α) :
    ∀ (S : Finset α), P S → (∀ y ∈ S, y ∉ xs → ¬ P (S.erase y)) →
    let B := (matroid_presence_greedy xs S).val σ
    B ⊆ S ∧ P B ∧ (∀ x ∈ B, ¬ P (B.erase x)) ∧
      (matroid_presence_greedy xs S).cost σ = xs.length := by
  induction xs with
  | nil =>
    intro S hS hess
    refine ⟨Finset.Subset.refl S, hS, ?_, rfl⟩
    intro x hx
    exact hess x hx List.not_mem_nil
  | cons x xs ih =>
    intro S hS hess
    dsimp [matroid_presence_greedy, ColoopLogLog.Prog.val, ColoopLogLog.Prog.cost]
    cases hb : σ (S.erase x)
    · dsimp [hb]
      have hnotP : ¬ P (S.erase x) := by
        intro hP
        have := (correct (S.erase x)).mpr hP
        rw [hb] at this
        contradiction
      have hess' : ∀ y ∈ S, y ∉ xs → ¬ P (S.erase y) := by
        intro y hy hyxs
        by_cases hyx : y = x
        · rw [hyx]; exact hnotP
        · have : y ∉ x :: xs := by simp [hyx, hyxs]
          exact hess y hy this
      have ih_res := ih S hS hess'
      refine ⟨ih_res.1, ih_res.2.1, ih_res.2.2.1, ?_⟩
      rw [ih_res.2.2.2]
      omega
    · dsimp [hb]
      have hP : P (S.erase x) := (correct (S.erase x)).mp hb
      have hess' : ∀ y ∈ S.erase x, y ∉ xs → ¬ P ((S.erase x).erase y) := by
        intro y hy hyxs
        rw [Finset.mem_erase] at hy
        have hnotcons : y ∉ x :: xs := by simp [hy.1, hyxs]
        have hnotP := hess y hy.2 hnotcons
        intro hP_erase
        have hsub : (S.erase x).erase y ⊆ S.erase y := Finset.erase_subset_erase y (Finset.erase_subset x S)
        exact hnotP (mono _ _ hsub hP_erase)
      have ih_res := ih (S.erase x) hP hess'
      refine ⟨ih_res.1.trans (Finset.erase_subset x S), ih_res.2.1, ih_res.2.2.1, ?_⟩
      rw [ih_res.2.2.2]
      omega

theorem matroid_presence_greedy_minimal
    {α : Type} [DecidableEq α] (P : Finset α → Prop)
    (mono : ∀ A B, A ⊆ B → P A → P B)
    (σ : Finset α → Bool) (correct : ∀ A, σ A=true ↔ P A)
    (xs : List α) (A : Finset α) (hA : P A)
    (covers : ∀ x, x ∈ A → x ∈ xs) :
    let B := (matroid_presence_greedy xs A).val σ
    B ⊆ A ∧ P B ∧ (∀ x ∈ B, ¬ P (B.erase x)) ∧
      (matroid_presence_greedy xs A).cost σ = xs.length := by
  have hess : ∀ y ∈ A, y ∉ xs → ¬ P (A.erase y) := by
    intro y hy hyxs
    exact False.elim (hyxs (covers y hy))
  exact matroid_presence_greedy_minimal_aux P mono σ correct xs A hA hess
