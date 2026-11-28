import AFTD.Prelude

/-!
# op_2378_nat_sInf_eq_of_mem_of_le

Topic: graphs   Node: 0d2cac7e14f2

Provenance: helper lemma. step towards op_2378_partial_r_two

For a nonempty set S of natural numbers with a least element m (given as a member m ∈ S that minorizes S), the infimum sInf S equals m.
-/

/-- Bookkeeping lemma computing `sInf` of a set of naturals from a member that minorizes it; used to evaluate `simple_graph_resistance` and `simple_graph_weak_oddness`. -/
theorem op_2378_nat_sInf_eq_of_mem_of_le (S : Set ℕ) (m : ℕ) (hm : m ∈ S) (h : ∀ n ∈ S, m ≤ n) : sInf S = m := le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ h)
