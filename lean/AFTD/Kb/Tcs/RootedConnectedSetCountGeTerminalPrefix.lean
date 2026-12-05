import AFTD.Prelude
import AFTD.Kb.Tcs.RootedConnectedSetsByOrderGeTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.TwoConnectedGraphHasBipolarPrefixSuffixOrder

/-!
# rooted_connected_set_count_ge_terminal_prefix

Topic: graphs   Node: f8cf2030bd9d

Provenance: helper lemma. Rooted branch comparison toward OP-2743, arXiv:2612.00029; computations 50242, 50246, 50247, 50273 and partial frontier search 50276.

For a connected finite rooted graph with at least two vertices, the number of connected vertex sets containing the root is at least that of the terminal prefix having the same order and the same number of cut vertices other than its root.
-/

set_option maxHeartbeats 900000
open Finset
namespace RootTotal1525
theorem staircase (l b : ℕ) :
    (∑ i ∈ range (l+b), max 1 (i+1-l)) = l + (b+1).choose 2 := by
  induction b with
  | zero =>
    have he : ∀ i ∈ range l, max 1 (i+1-l)=1 := by
      intro i hi
      have : i<l := mem_range.mp hi
      omega
    simp [sum_congr rfl he]
  | succ b ih =>
    rw [Nat.add_succ,sum_range_succ,ih]
    have h : max 1 (l+b+1-l) = b+1 := by omega
    rw [h,Nat.choose_succ_succ (b+1) 1,Nat.choose_one_right]
    ac_rfl
end RootTotal1525

open Finset in
theorem rooted_connected_set_count_ge_terminal_prefix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hg : G.Connected)
    (hsize : 2 ≤ Fintype.card V - ((CycleCut1491.cuts G).erase r).card) :
    let l := ((CycleCut1491.cuts G).erase r).card
    let P := CutRootTransfer1491.terminalPrefix (Fintype.card V - l) hsize l
    connected_vertex_subset_count_through P.graph P.root ≤ connected_vertex_subset_count_through G r := by
  classical
  let n := Fintype.card V
  let l := ((CycleCut1491.cuts G).erase r).card
  let b := n-l-1
  change 2 ≤ n-l at hsize
  have he : n=l+b+1 := by dsimp [b]; omega
  dsimp only
  rw [CutRootTransfer1491.prefix_count]
  let D : Finset (Finset V) := (univ : Finset (Finset V)).filter (fun S : Finset V => r∈S ∧ (G.induce (S:Set V)).Connected)
  let f := fun k => (RootGrow1525.family G {r} k).card
  have part : D.card=∑ k∈range (n+1), f k := by
    have hmap : (D : Set (Finset V)).MapsTo Finset.card (range (n+1)) := by
      intro S _
      exact mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro k _
    apply congrArg Finset.card
    ext S
    simp [D,RootGrow1525.family,and_assoc,and_comm,and_left_comm]
  have full : BipolarCut1491.Conn G (univ : Finset V) := by
    have e : ((univ : Finset V) : Set V) = Set.univ := by ext; simp
    change (G.induce ((univ : Finset V) : Set V)).Connected
    rw [e]
    exact (CycleCut1491.full_iff G).2 hg
  have hn : 1 ≤ f n := card_pos.mpr ⟨univ,RootGrow1525.mem_family.mpr ⟨card_univ,subset_univ _,full⟩⟩
  have low : ∀ i∈range (l+b), max 1 (i+1-l) ≤ f (i+1) := by
    intro i hi
    have hi' := mem_range.mp hi
    let d := n-(i+1)
    have hd : 1≤d := by dsimp [d]; omega
    have hdn : d<n := by dsimp [d]; omega
    have h := rooted_connected_sets_by_order_ge_terminal_prefix G r hg d hd hdn
    dsimp only at h
    rw [RootGrow1525.count_eq] at h
    change max 1 (n-l-d) ≤ f (n-d) at h
    have h₁ : n-d=i+1 := by dsimp [d]; omega
    have h₂ : n-l-d=i+1-l := by dsimp [d]; omega
    rwa [h₁,h₂] at h
  have hs := sum_le_sum low
  rw [RootTotal1525.staircase] at hs
  have ht : connected_vertex_subset_count_through G r=D.card := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext T
    simp [D]
  rw [ht]
  change 1+(n-l).choose 2+l ≤ D.card
  rw [part,sum_range_succ]
  have split : (∑ i∈range n, f i) = (∑ i∈range (l+b), f (i+1))+f 0 := by
    rw [he,sum_range_succ']
  rw [split]
  have : n-l=b+1 := by omega
  rw [this]
  omega
