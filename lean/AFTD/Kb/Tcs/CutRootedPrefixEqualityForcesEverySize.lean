import AFTD.Prelude
import AFTD.Kb.Tcs.RootedConnectedSetCountGeTerminalPrefix
import AFTD.Kb.Tcs.RootedConnectedSetsByOrderGeTerminalPrefix
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.TwoConnectedGraphHasBipolarPrefixSuffixOrder

/-!
# cut_rooted_prefix_equality_forces_every_size

Topic: graphs   Node: 8b1674539468

Provenance: helper lemma. Equality in the rooted branch comparison for OP-2743 (arXiv:2612.00029).

If the total number of connected sets containing the root in a finite connected graph with effective size at least two equals the terminal-prefix minimum, then every proper size layer attains its own minimum. At size k between one and n minus one this minimum is the maximum of one and k minus the number of nonroot cut vertices.
-/

open Finset in
theorem cut_rooted_prefix_equality_forces_every_size {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hg : G.Connected)
    (hsize : 2 ≤ Fintype.card V - ((CycleCut1491.cuts G).erase r).card)
    (heq : connected_vertex_subset_count_through G r =
      1 + (Fintype.card V - ((CycleCut1491.cuts G).erase r).card).choose 2 + ((CycleCut1491.cuts G).erase r).card)
    (k : ℕ) (hpos : 1 ≤ k) (hkn : k < Fintype.card V) :
    connected_vertex_subset_count_through_set_of_card G {r} k =
      max 1 (k-((CycleCut1491.cuts G).erase r).card) := by
  classical
  let n := Fintype.card V
  let l := ((CycleCut1491.cuts G).erase r).card
  let b := n-l-1
  change 2 ≤ n-l at hsize
  have he : n=l+b+1 := by dsimp [b]; omega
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
  have hj : k-1∈range (l+b) := mem_range.mpr (by change k<n at hkn; omega)
  have hj' : k-1+1=k := by omega
  rw [RootGrow1525.count_eq]
  change f k=max 1 (k-l)
  have hlo := low (k-1) hj
  rw [hj'] at hlo
  by_contra hne
  have hlt : max 1 (k-l)<f k := by omega
  have strict := sum_lt_sum low (show ∃ i∈range (l+b), max 1 (i+1-l)<f (i+1) from
    ⟨k-1,hj,by simpa only [hj'] using hlt⟩)
  rw [RootTotal1525.staircase] at strict
  have ht : connected_vertex_subset_count_through G r = D.card := by
    unfold connected_vertex_subset_count_through
    apply congrArg Finset.card
    ext T
    simp [D]
  rw [ht] at heq
  change D.card=1+(n-l).choose 2+l at heq
  rw [part,sum_range_succ] at heq
  have split : (∑ i∈range n, f i) = (∑ i∈range (l+b), f (i+1))+f 0 := by
    rw [he,sum_range_succ']
  rw [split,show n-l=b+1 by omega] at heq
  omega
