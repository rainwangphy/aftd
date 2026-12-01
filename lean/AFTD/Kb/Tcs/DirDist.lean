import AFTD.Prelude
import AFTD.Kb.Tcs.IsDirPath

/-!
# dir_dist

Topic: algorithms   Node: ddb0c40d1119

Provenance: original. Related work: arXiv:2611.02154, Section 2

The directed shortest-path distance between vertices s and t in a digraph with unit arc lengths taking values in WithTop ℕ (evaluating to ⊤ if no directed path exists), defined as the infimum ⨅ over all lists p : List V satisfying is_dir_path adj p s t of (p.length - 1 : WithTop ℕ).
-/

/-- The directed shortest-path distance from s to t taking values in WithTop Nat. -/
noncomputable def dir_dist {V : Type*} (adj : V → V → Prop) (s t : V) : WithTop ℕ := ⨅ (p : List V) (_ : is_dir_path adj p s t), (p.length - 1 : WithTop ℕ)
