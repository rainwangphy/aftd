import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionPowerRows
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionPowerFace
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_step_of_complete_core

Topic: combinatorics   Node: afa428c27ae7

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. A reduction of the raw step by deleting redundant edges for the p-packing event. See raw-products.md.

Suppose a subhypergraph has exactly the same p-packing masks as the full hypergraph, and on the full ground each regular mask of the subhypergraph at layer j has p−j disjoint edges of that subhypergraph in its complement. Any site witnessing the raw power step for the subhypergraph works for the larger one.
-/

namespace Retain.Slice
open Finset Power
open scoped Classical
variable {V : Type} [DecidableEq V] {G H : Finset (Finset V)}
  {U W X : Finset V} {v : V} {p j : ℕ}

lemma more_edges (s : G ⊆ H) (x : Pack G X j) : Pack H X j := by
  obtain ⟨M,m,a,b⟩ := pack_iff.mp x
  exact pack_iff.mpr ⟨M,m,fun e h => ⟨s (a e h).1,(a e h).2⟩,b⟩

lemma protects (s : G ⊆ H) (hne : ∀ a ∈ H, a.Nonempty) (b : j ≤ p)
    (x : X ⊆ W) (k : keep G W p j X) (c : Pack G (W \ X) (p-j)) :
    keep H W p j X := by
  refine ⟨more_edges s k.1,?_⟩
  rintro ⟨Z,z,t,f⟩
  have sz := mem_powerset.mp z
  apply f
  have a := join_pack hne t (more_edges s c)
    (Disjoint.mono_left sz disjoint_sdiff_self_right)
  rw [Nat.add_sub_of_le b] at a
  apply grow a
  intro i hi
  rcases mem_union.mp hi with u|u
  · exact mem_sdiff.mpr ⟨x (sz u),fun q => (mem_sdiff.mp q).2 u⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,
      fun q => (mem_sdiff.mp u).2 (mem_sdiff.mp q).1⟩

lemma rows_mono (s : G ⊆ H) (hne : ∀ a ∈ H, a.Nonempty) (b : j ≤ p)
    (same : ∀ Y ⊆ insert v U, Pack H Y p → Pack G Y p)
    (cut : ∀ Y ⊆ insert v U, keep G (insert v U) p j Y →
      Pack G (insert v U \ Y) (p-j))
    (x : X ⊆ U) (a : row G U v p j X) : row H U v p j X := by
  rcases a with a | ⟨a,r⟩
  · have hx := insert_subset_insert v x
    exact Or.inl (protects s hne b hx a (cut _ hx a))
  have hx := x.trans (subset_insert v U)
  refine Or.inr ⟨protects s hne b hx a (cut _ hx a),?_⟩
  intro q
  apply r
  refine ⟨a.1,?_⟩
  rintro ⟨Z,z,t,f⟩
  exact q.2 ⟨Z,z,more_edges s t,fun u =>
    f (same _ (sdiff_subset.trans (subset_insert v U)) u)⟩

lemma delta_mono (s : G ⊆ H) (hne : ∀ a ∈ H, a.Nonempty) (b : j ≤ p)
    (hv : v ∉ U) (same : ∀ Y ⊆ insert v U, Pack H Y p → Pack G Y p)
    (cut : ∀ Y ⊆ insert v U, keep G (insert v U) p j Y →
      Pack G (insert v U \ Y) (p-j)) :
    Vj G (insert v U) p j - Vj G U p j ≤
    Vj H (insert v U) p j - Vj H U p j := by
  have a : cnt U (row G U v p j) ≤ cnt U (row H U v p j) :=
    cnt_le fun _ x h => rows_mono s hne b same cut x h
  have eq : columns G U v p = columns H U v p := by
    ext L
    simp only [columns,mem_filter]
    exact and_congr_right fun _ =>
      ⟨more_edges s, same _ (insert_subset_insert _ sdiff_subset)⟩
  rw [matching_retention_power_rows G U v p j hv,
      matching_retention_power_rows H U v p j hv,eq]
  omega
end Retain.Slice

open Finset Retain Retain.Slice Retain.Power in
/-- Suppose a subhypergraph has exactly the same p-packing masks as the full hypergraph, and on the full ground each regular mask of the subhypergraph at layer j has p−j disjoint edges of that subhypergraph in its complement. Any site witnessing the raw power step for the subhypergraph works for the larger one. -/
theorem matching_retention_step_of_complete_core {V : Type} [DecidableEq V]
    {G H : Finset (Finset V)} {W : Finset V} {p : ℕ}
    (s : G ⊆ H) (hne : ∀ a ∈ H, a.Nonempty)
    (same : ∀ Y ⊆ W, Pack H Y p → Pack G Y p)
    (cut : ∀ j ≤ p, ∀ Y ⊆ W, keep G W p j Y → Pack G (W \ Y) (p-j))
    (h : Step G W p) : Step H W p := by
  obtain ⟨v,hv,d⟩ := h
  refine ⟨v,hv,?_⟩
  have a : sumV G W p - sumV G (W.erase v) p ≤
      sumV H W p - sumV H (W.erase v) p := by
    unfold sumV
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have b := Nat.le_of_lt_succ (mem_range.mp hj)
    have e := delta_mono s hne b (notMem_erase v W)
      (p := p) (by rwa [insert_erase hv]) (by rw [insert_erase hv]; exact cut j b)
    rwa [insert_erase hv] at e
  omega
