import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTreeCode
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# guillotine_tree_code_prefix_free

Topic: algorithms   Node: f557723903d5

Provenance: helper lemma. Sanity lemma for guillotine_tree_code, the tree code in the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard)).

The tree code is a prefix code: if guillotine_tree_code t1 ++ s1 = guillotine_tree_code t2 ++ s2 then t1 = t2 and s1 = s2.
-/

theorem guillotine_tree_code_prefix_free (t1 t2 : GuillotineTree ℕ) (s1 s2 : List Bool)
    (h : guillotine_tree_code t1 ++ s1 = guillotine_tree_code t2 ++ s2) : t1 = t2 ∧ s1 = s2 := by
  induction t1 generalizing t2 s1 s2 with
  | leaf => cases t2 <;> simp_all [guillotine_tree_code]
  | cutH y a b iha ihb =>
    cases t2 with
    | leaf => simp [guillotine_tree_code] at h
    | cutV => simp [guillotine_tree_code] at h
    | cutH y' a' b' =>
      simp only [guillotine_tree_code, List.cons_append, List.nil_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨rfl, k1⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
      obtain ⟨rfl, k2⟩ := iha _ _ _ k1
      obtain ⟨rfl, k3⟩ := ihb _ _ _ k2
      exact ⟨rfl, k3⟩
  | cutV y a b iha ihb =>
    cases t2 with
    | leaf => simp [guillotine_tree_code] at h
    | cutH => simp [guillotine_tree_code] at h
    | cutV y' a' b' =>
      simp only [guillotine_tree_code, List.cons_append, List.nil_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨rfl, k1⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
      obtain ⟨rfl, k2⟩ := iha _ _ _ k1
      obtain ⟨rfl, k3⟩ := ihb _ _ _ k2
      exact ⟨rfl, k3⟩
