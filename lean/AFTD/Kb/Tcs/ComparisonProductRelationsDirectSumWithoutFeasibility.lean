import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonProductRelationsDirectSum
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# comparison_product_relations_direct_sum_without_feasibility

Topic: algorithms   Node: 259e20bcbb0e

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

For two nonempty independent comparison tasks in separated weight intervals, a joint tree satisfying both output relations has depth at least the sum of any lower bounds for the individual tasks, without separate assumptions that individual solving trees exist.
-/

open scoped Classical

private noncomputable def project_left_1390 {a b : ℕ} {A B : Type} (v : Fin b → ℝ) :
    ComparisonDecisionTree (a+b) (A × B) → ComparisonDecisionTree a A
  | .leaf z => .leaf z.1
  | .branch i j l r =>
      Fin.addCases (fun i' => Fin.addCases
        (fun j' => .branch i' j' (project_left_1390 v l) (project_left_1390 v r))
        (fun _ => project_left_1390 v l) j)
        (fun i' => Fin.addCases
          (fun _ => project_left_1390 v r)
          (fun j' => if v i' < v j' then project_left_1390 v l else project_left_1390 v r) j) i

private noncomputable def project_right_1390 {a b : ℕ} {A B : Type} (u : Fin a → ℝ) :
    ComparisonDecisionTree (a+b) (A × B) → ComparisonDecisionTree b B
  | .leaf z => .leaf z.2
  | .branch i j l r =>
      Fin.addCases (fun i' => Fin.addCases
        (fun j' => if u i' < u j' then project_right_1390 u l else project_right_1390 u r)
        (fun _ => project_right_1390 u l) j)
        (fun i' => Fin.addCases
          (fun _ => project_right_1390 u r)
          (fun j' => .branch i' j' (project_right_1390 u l) (project_right_1390 u r)) j) i

private lemma project_left_eval_1390 {a b : ℕ} {A B : Type} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (sep : ∀ i j, u i < v j) (t : ComparisonDecisionTree (a+b) (A × B)) :
    comparison_decision_tree_eval u (project_left_1390 v t) =
      (comparison_decision_tree_eval (Fin.addCases u v) t).1 := by
  classical
  induction t with
  | leaf z => rfl
  | branch i j l r hl hr =>
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        by_cases h : u i < u j <;> simp [project_left_1390,comparison_decision_tree_eval,h,hl,hr]
      | right j => simp [project_left_1390,comparison_decision_tree_eval,sep i j,hl]
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [project_left_1390,comparison_decision_tree_eval,not_lt.mpr (le_of_lt (sep j i)),hr]
      | right j =>
        by_cases h : v i < v j <;>
          simp [project_left_1390,comparison_decision_tree_eval,h,hl,hr]

private lemma project_right_eval_1390 {a b : ℕ} {A B : Type} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (sep : ∀ i j, u i < v j) (t : ComparisonDecisionTree (a+b) (A × B)) :
    comparison_decision_tree_eval v (project_right_1390 u t) =
      (comparison_decision_tree_eval (Fin.addCases u v) t).2 := by
  classical
  induction t with
  | leaf z => rfl
  | branch i j l r hl hr =>
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        by_cases h : u i < u j <;>
          simp [project_right_1390,comparison_decision_tree_eval,h,hl,hr]
      | right j => simp [project_right_1390,comparison_decision_tree_eval,sep i j,hl]
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [project_right_1390,comparison_decision_tree_eval,not_lt.mpr (le_of_lt (sep j i)),hr]
      | right j =>
        by_cases h : v i < v j <;> simp [project_right_1390,comparison_decision_tree_eval,h,hl,hr]

theorem comparison_product_relations_direct_sum_without_feasibility
    {a b : ℕ} {X Y A B : Type} [Nonempty X] [Nonempty Y]
    (u : X → Fin a → ℝ) (v : Y → Fin b → ℝ) (f : X → A → Prop) (g : Y → B → Prop)
    (sep : ∀ x y i j, u x i < v y j)
    (d1 d2 : ℕ)
    (h1 : ∀ t : ComparisonDecisionTree a A,
      (∀ x, f x (comparison_decision_tree_eval (u x) t)) → d1 ≤ comparison_decision_tree_depth t)
    (h2 : ∀ t : ComparisonDecisionTree b B,
      (∀ y, g y (comparison_decision_tree_eval (v y) t)) → d2 ≤ comparison_decision_tree_depth t)
    (t : ComparisonDecisionTree (a+b) (A × B))
    (correct : ∀ x y,
      f x (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) t).1 ∧
      g y (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) t).2) :
    d1 + d2 ≤ comparison_decision_tree_depth t := by
  classical
  let x0 : X := Classical.choice inferInstance
  let y0 : Y := Classical.choice inferInstance
  have hx : ∃ q : ComparisonDecisionTree a A, ∀ x, f x (comparison_decision_tree_eval (u x) q) := by
    refine ⟨project_left_1390 (v y0) t, ?_⟩
    intro x
    rw [project_left_eval_1390 (u x) (v y0) (sep x y0) t]
    exact (correct x y0).1
  have hy : ∃ q : ComparisonDecisionTree b B, ∀ y, g y (comparison_decision_tree_eval (v y) q) := by
    refine ⟨project_right_1390 (u x0) t, ?_⟩
    intro y
    rw [project_right_eval_1390 (u x0) (v y) (sep x0 y) t]
    exact (correct x0 y).2
  exact comparison_product_relations_direct_sum u v f g sep hx hy d1 d2 h1 h2 t correct
