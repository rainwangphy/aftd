import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3DefectSum

/-!
# f3_line_count_subspace

Topic: combinatorics   Node: 6e417edc107b

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For d ≤ n there exists a subset of the ternary n-space of size 3^d containing exactly 3^d(3^d−1)/6 lines.
-/

theorem f3_line_count_subspace {n d : ℕ} (hd : d ≤ n) :
    ∃ A : Finset (Fin n → ZMod 3), A.card = 3^d ∧
      6 * f3_line_count A = 3^d * (3^d - 1) := by
  let e : (Fin d → ZMod 3) → (Fin n → ZMod 3) :=
    fun x i => if h : i.val < d then x ⟨i.val,h⟩ else 0
  have he : Function.Injective e := by
    intro x y hxy
    funext i
    have hh := congrFun hxy (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin n)
    simpa [e, i.isLt] using hh
  let A := Finset.univ.image e
  have hA : A.card = 3^d := by
    unfold A
    rw [Finset.card_image_of_injective _ he, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hclosed : ∀ x ∈ A, ∀ y ∈ A, -(x+y) ∈ A := by
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨-(u+v), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < d <;> simp [e, hi]
  have hz : (∑ x ∈ A, f3_defect A x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    unfold f3_defect
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (fun y hy h => h (hclosed x hx y hy))
  refine ⟨A,hA,?_⟩
  have hsum := f3_defect_sum A
  rw [hz, hA, zero_add] at hsum
  rw [Nat.mul_sub, Nat.mul_one, ← hsum, Nat.add_sub_cancel]
