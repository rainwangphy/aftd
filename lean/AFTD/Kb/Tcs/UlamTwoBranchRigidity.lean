import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_two_branch_rigidity

Topic: combinatorics   Node: a4fe9f585430

Provenance: helper lemma. IN-3898, OP-4544. Checks a proposed label-dependent change of probabilities for the fixed-length comparison in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/path.md. Related to the diameter question in arXiv:2403.02276 Conjecture 1.

Two real rectangular matrices have the same row sums and the same column sums. Suppose their combined support is covered by two strictly increasing partial matchings, meaning each position is given one of two colors and any two distinct supported positions of the same color are strictly ordered in both coordinates in the same direction. Then the matrices are identical.
-/

namespace UPathRigid
open Finset

private lemma partner {α : Type} [Fintype α] (f : α → ℝ)
    (zero : ∑ x, f x = 0) (a : α) (ha : f a ≠ 0) :
    ∃ b, b ≠ a ∧ f b ≠ 0 := by
  by_contra! h
  exact ha ((sum_eq_single a (fun b _ ne => h b ne) (by simp)).symm.trans zero)

end UPathRigid
open Finset UPathRigid

theorem ulam_two_branch_rigidity {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (rows : ∀ i, ∑ j, A i j = ∑ j, B i j)
    (cols : ∀ j, ∑ i, A i j = ∑ i, B i j)
    (color : Fin m → Fin n → Bool)
    (strict : ∀ i j k l, A i j ≠ 0 ∨ B i j ≠ 0 → A k l ≠ 0 ∨ B k l ≠ 0 →
      color i j = color k l →
      (i = k ∧ j = l) ∨ (i < k ∧ j < l) ∨ (k < i ∧ l < j)) :
    A = B := by
  classical
  let d (i : Fin m) (j : Fin n) := A i j - B i j
  let S := univ.filter fun i => ∃ j, d i j ≠ 0
  have live (i : Fin m) (j : Fin n) (h : d i j ≠ 0) : A i j ≠ 0 ∨ B i j ≠ 0 := by
    by_contra! bad
    exact h (by simp [d,bad])
  suffices emp : ¬ S.Nonempty by
    funext i j
    exact sub_eq_zero.mp (by
      by_contra bad
      exact emp ⟨i,mem_filter.mpr ⟨mem_univ _,j,bad⟩⟩)
  intro ne
  let i := S.min' ne
  obtain ⟨a,ha⟩ := (mem_filter.mp (min'_mem S ne)).2
  obtain ⟨b,ba,hb⟩ := partner (d i) (by simp [d,sum_sub_distrib,rows]) a ha
  have two : ∃ j k, j < k ∧ d i j ≠ 0 ∧ d i k ≠ 0 := by
    rcases lt_or_gt_of_ne ba with h|h
    · exact ⟨b,a,h,hb,ha⟩
    exact ⟨a,b,h,ha,hb⟩
  obtain ⟨j,k,jk,hj,hk⟩ := two
  obtain ⟨r,ri,hr⟩ := partner (fun s => d s j) (by simp [d,sum_sub_distrib,cols]) i hj
  have ir : i < r := lt_of_le_of_ne
    (min'_le S r (mem_filter.mpr ⟨mem_univ _,j,hr⟩)) ri.symm
  have u := strict _ _ _ _ (live i j hj) (live i k hk)
  have v := strict _ _ _ _ (live i j hj) (live r j hr)
  have w := strict _ _ _ _ (live i k hk) (live r j hr)
  have uv : color i j ≠ color i k := fun h => by have := u h; omega
  have vv : color i j ≠ color r j := fun h => by have := v h; omega
  have wv : color i k ≠ color r j := fun h => by have := w h; omega
  cases e : color i j <;> cases f : color i k <;> cases g : color r j <;>
    simp_all
