import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineInstanceCode
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.GuillotineTreeCodePrefixFree
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.GuillotineTreeCode

/-!
# guillotine_instance_code_injective

Topic: algorithms   Node: 0975e6ca6a27

Provenance: helper lemma. Sanity lemma for guillotine_instance_code, the input encoding in the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard)): distinct instances have distinct words.

The instance encoding is injective: if guillotine_instance_code b t = guillotine_instance_code b' t' then b = b' and t = t'.
-/

theorem guillotine_instance_code_injective (b b' : BoundingBox ℕ) (t t' : GuillotineTree ℕ)
    (h : guillotine_instance_code b t = guillotine_instance_code b' t') : b = b' ∧ t = t' := by
  unfold guillotine_instance_code at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨h2, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨h3, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨h4, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨h5, -⟩ := guillotine_tree_code_prefix_free t t' [] [] (by simpa using h)
  cases b; cases b'; simp_all
