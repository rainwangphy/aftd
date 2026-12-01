import AFTD.Prelude
import AFTD.Kb.Tcs.OAWInstance

/-!
# adwords_instance_big

Topic: online_algorithms   Node: d89b65a5e4ca

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 0.D.2

The big-edge restriction I_B of an instance I keeps the same budgets but restricts queries to eligible advertisers whose bid is strictly greater than B_i / 2 and at most B_i.
-/

/-- The restriction of an AdWords instance to big usable edges (bids between half budget and full budget). -/
noncomputable def adwords_instance_big {n m : ℕ} (I : OAWInstance n m) : OAWInstance n m where
  B := I.B
  B_pos := I.B_pos
  E j := (I.E j).filter (fun i => I.B i / 2 < I.b i j ∧ I.b i j ≤ I.B i)
  b i j := if i ∈ I.E j ∧ I.B i / 2 < I.b i j ∧ I.b i j ≤ I.B i then I.b i j else 0
  b_nonneg i j := by
    split_ifs
    · exact I.b_nonneg i j
    · rfl
  b_zero i j hij := by
    split_ifs with h
    · exact False.elim (hij (Finset.mem_filter.2 ⟨h.1, h.2.1, h.2.2⟩))
    · rfl
