import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# comparison_product_relations_direct_sum

Topic: algorithms   Node: 9589c370480e

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; separated-interval comparison adversary.

For two independent, solvable comparison tasks with a fixed separation of their input weights and any relations specifying acceptable outputs, a comparison tree solving both needs at least the sum of the independent worst-case depth lower bounds.
-/

namespace MstComparisonRelation

def solves {n : ℕ} {X B : Type} (w : X → Fin n → ℝ) (f : X → B → Prop)
    (S : Set X) (t : ComparisonDecisionTree n B) : Prop :=
  ∀ x ∈ S, f x (comparison_decision_tree_eval (w x) t)

noncomputable def cost {n : ℕ} {X B : Type} (w : X → Fin n → ℝ) (f : X → B → Prop)
    (S : Set X) : ℕ :=
  sInf {d | ∃ t : ComparisonDecisionTree n B, solves w f S t ∧ comparison_decision_tree_depth t = d}

theorem cost_le {n : ℕ} {X B : Type} {w : X → Fin n → ℝ} {f : X → B → Prop}
    {S : Set X} {t : ComparisonDecisionTree n B} (h : solves w f S t) :
    cost w f S ≤ comparison_decision_tree_depth t :=
  Nat.sInf_le ⟨t, h, rfl⟩

theorem optimal {n : ℕ} {X B : Type} {w : X → Fin n → ℝ} {f : X → B → Prop}
    (feasible : ∃ t, solves w f Set.univ t) (S : Set X) :
    ∃ t, solves w f S t ∧ comparison_decision_tree_depth t = cost w f S := by
  apply Nat.sInf_mem (s := {d : ℕ | ∃ t, solves w f S t ∧ comparison_decision_tree_depth t = d})
  obtain ⟨t, ht⟩ := feasible
  exact ⟨_, t, fun x _ => ht x trivial, rfl⟩

theorem preserve {n : ℕ} {X B : Type} {w : X → Fin n → ℝ} {f : X → B → Prop}
    (feasible : ∃ t, solves w f Set.univ t) (S : Set X) (hn : S.Nonempty) (i j : Fin n) :
    ∃ T ⊆ S, T.Nonempty ∧ cost w f S ≤ cost w f T + 1 ∧
      ((∀ x ∈ T, w x i < w x j) ∨ (∀ x ∈ T, ¬ w x i < w x j)) := by
  classical
  let L := {x ∈ S | w x i < w x j}
  let R := {x ∈ S | ¬ w x i < w x j}
  by_cases hl : L.Nonempty
  · by_cases hr : R.Nonempty
    · obtain ⟨l, hw, hd⟩ := optimal feasible L
      obtain ⟨r, hw', hd'⟩ := optimal feasible R
      have hb : solves w f S (.branch i j l r) := by
        intro x hx
        by_cases hij : w x i < w x j
        · simpa [comparison_decision_tree_eval,hij] using hw x ⟨hx, hij⟩
        · simpa [comparison_decision_tree_eval,hij] using hw' x ⟨hx, hij⟩
      have hc := cost_le hb
      simp only [comparison_decision_tree_depth,hd,hd'] at hc
      by_cases h : cost w f L ≤ cost w f R
      · exact ⟨R, fun _ h => h.1, hr, by omega, Or.inr fun _ h => h.2⟩
      · exact ⟨L, fun _ h => h.1, hl, by omega, Or.inl fun _ h => h.2⟩
    · refine ⟨S, Set.Subset.rfl, hn, by omega, Or.inl ?_⟩
      exact fun x hx => by_contra fun h => hr ⟨x, hx, h⟩
  · refine ⟨S, Set.Subset.rfl, hn, by omega, Or.inr ?_⟩
    exact fun x hx h => hl ⟨x, hx, h⟩

end MstComparisonRelation

theorem comparison_depth_relation_lower_bound_for_separated_product
    {a b : ℕ} {X Y A B : Type}
    (u : X → Fin a → ℝ) (v : Y → Fin b → ℝ) (f : X → A → Prop) (g : Y → B → Prop)
    (sep : ∀ x y i j, u x i < v y j)
    (hx : ∃ t, MstComparisonRelation.solves u f Set.univ t) (hy : ∃ t, MstComparisonRelation.solves v g Set.univ t)
    (t : ComparisonDecisionTree (a+b) (A × B)) (S : Set X) (U : Set Y)
    (hs : S.Nonempty) (hu : U.Nonempty)
    (correct : ∀ x ∈ S, ∀ y ∈ U,
        f x (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) t).1 ∧
        g y (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) t).2) :
    MstComparisonRelation.cost u f S + MstComparisonRelation.cost v g U ≤ comparison_decision_tree_depth t := by
  classical
  induction t generalizing S U with
  | leaf z =>
    obtain ⟨x₀,hx₀⟩ := hs
    obtain ⟨y₀,hy₀⟩ := hu
    have h₁ : MstComparisonRelation.solves u f S (.leaf z.1) := fun x h => (correct x h y₀ hy₀).1
    have h₂ : MstComparisonRelation.solves v g U (.leaf z.2) := fun y h => (correct x₀ hx₀ y h).2
    simpa [comparison_decision_tree_depth] using Nat.add_le_add (MstComparisonRelation.cost_le h₁) (MstComparisonRelation.cost_le h₂)
  | branch i j l r il ir =>
    simp only [comparison_decision_tree_depth]
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        obtain ⟨T,sub,ne,keep,test⟩ := MstComparisonRelation.preserve hx S hs i j
        rcases test with h | h
        · have h' := il T U ne hu (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_left, h x hx'] using correct x (sub hx') y hy')
          omega
        · have h' := ir T U ne hu (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_left, h x hx'] using correct x (sub hx') y hy')
          omega
      | right j =>
        have h' := il S U hs hu (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_left, Fin.addCases_right,sep x y i j] using correct x hx' y hy')
        omega
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have h' := ir S U hs hu (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_left, Fin.addCases_right,not_lt.mpr (le_of_lt (sep x y j i))] using correct x hx' y hy')
        omega
      | right j =>
        obtain ⟨T,sub,ne,keep,test⟩ := MstComparisonRelation.preserve hy U hu i j
        rcases test with h | h
        · have h' := il S T hs ne (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_right,h y hy'] using correct x hx' y (sub hy'))
          omega
        · have h' := ir S T hs ne (fun x hx' y hy' => by simpa [comparison_decision_tree_eval, Fin.addCases_right,h y hy'] using correct x hx' y (sub hy'))
          omega

theorem comparison_product_relations_direct_sum
    {a b : ℕ} {X Y A B : Type} [Nonempty X] [Nonempty Y]
    (u : X → Fin a → ℝ) (v : Y → Fin b → ℝ) (f : X → A → Prop) (g : Y → B → Prop)
    (sep : ∀ x y i j, u x i < v y j)
    (hx : ∃ t : ComparisonDecisionTree a A, ∀ x, f x (comparison_decision_tree_eval (u x) t))
    (hy : ∃ t : ComparisonDecisionTree b B, ∀ y, g y (comparison_decision_tree_eval (v y) t))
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
  have hx' : ∃ t, MstComparisonRelation.solves u f Set.univ t := by
    obtain ⟨t,ht⟩ := hx
    exact ⟨t,fun x _ => ht x⟩
  have hy' : ∃ t, MstComparisonRelation.solves v g Set.univ t := by
    obtain ⟨t,ht⟩ := hy
    exact ⟨t,fun y _ => ht y⟩
  obtain ⟨t1,ht1,eq1⟩ := MstComparisonRelation.optimal hx' Set.univ
  obtain ⟨t2,ht2,eq2⟩ := MstComparisonRelation.optimal hy' Set.univ
  have hl1 : d1 ≤ MstComparisonRelation.cost u f Set.univ := by
    rw [← eq1]
    exact h1 t1 (fun x => ht1 x (Set.mem_univ x))
  have hl2 : d2 ≤ MstComparisonRelation.cost v g Set.univ := by
    rw [← eq2]
    exact h2 t2 (fun y => ht2 y (Set.mem_univ y))
  have hsum := comparison_depth_relation_lower_bound_for_separated_product
    u v f g sep hx' hy' t Set.univ Set.univ Set.univ_nonempty Set.univ_nonempty
      (fun x _ y _ => correct x y)
  omega
