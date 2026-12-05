import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetsEachOrderLowerBound
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.TwoConnectedGraphHasBipolarPrefixSuffixOrder
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor

/-!
# rooted_connected_sets_by_order_ge_terminal_prefix

Topic: graphs   Node: 4ebe3f2b2c8c

Provenance: helper lemma. Rooted branch comparison toward OP-2743, arXiv:2612.00029; computation 50278.

For a connected finite rooted graph of order n, put a equal to n minus its number of nonroot cut vertices. For each deletion size d with 1≤d<n, there are at least max(1,a−d) connected induced vertex sets of order n−d containing the root.
-/

set_option maxHeartbeats 900000
open Finset
namespace RootGrow1525
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem grow (G : SimpleGraph V) {U S : Finset V}
    (hc : BipolarCut1491.Conn G U) (hs : S ⊆ U) (hne : S.Nonempty)
    (hlt : S.card < U.card) (hS : BipolarCut1491.Conn G S) :
    ∃ v ∈ U, v ∉ S ∧ BipolarCut1491.Conn G (insert v S) := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨a,_,b,hb,ha,hb',hab⟩ := BipolarCut1491.boundary G U hc (fun x => x ∈ S)
    (hs hu) hz hu hz'
  exact ⟨b,hb,hb',BipolarCut1491.insert_adj G S hS ha hab⟩

theorem extendTo (G : SimpleGraph V) {U S : Finset V}
    (hc : BipolarCut1491.Conn G U) (hs : S ⊆ U) (hne : S.Nonempty)
    (hS : BipolarCut1491.Conn G S) (k : ℕ) (hsk : S.card ≤ k) (hku : k ≤ U.card) :
    ∃ T : Finset V, S ⊆ T ∧ T ⊆ U ∧ T.card=k ∧ BipolarCut1491.Conn G T := by
  classical
  by_cases he : S.card=k
  · exact ⟨S,Subset.rfl,hs,he,hS⟩
  obtain ⟨v,hv,hout,hc'⟩ := grow G hc hs hne (by omega) hS
  have hcard := Finset.card_insert_of_notMem hout
  obtain ⟨T,hT,hU,hk,ht⟩ := extendTo G hc (Finset.insert_subset hv hs) (Finset.insert_nonempty v S)
    hc' k (by omega) hku
  exact ⟨T,(Finset.subset_insert v S).trans hT,hU,hk,ht⟩
termination_by k-S.card
decreasing_by omega

noncomputable def family (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Finset (Finset V) := by
  classical exact univ.filter (fun T : Finset V => T.card=k ∧ S⊆T ∧ BipolarCut1491.Conn G T)
@[simp] theorem mem_family {G : SimpleGraph V} {S T : Finset V} {k : ℕ} :
    T∈family G S k ↔ T.card=k ∧ S⊆T ∧ BipolarCut1491.Conn G T := by classical simp [family]

theorem count_eq (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    connected_vertex_subset_count_through_set_of_card G S k = (family G S k).card := by
  classical
  unfold connected_vertex_subset_count_through_set_of_card family
  apply congrArg Finset.card
  ext T
  simp [BipolarCut1491.Conn]

theorem growBound (G : SimpleGraph V) (hg : G.Connected) (S : Finset V)
    (hne : S.Nonempty) (hS : BipolarCut1491.Conn G S) (k : ℕ) (hsk : S.card ≤ k)
    (hk : k < Fintype.card V) :
    k+1 ≤ (family G S k).card + S.card + ((CycleCut1491.cuts G) \ S).card := by
  classical
  let C := CycleCut1491.cuts G
  have full : BipolarCut1491.Conn G (univ : Finset V) := by
    have e : ((univ : Finset V) : Set V) = Set.univ := by ext; simp
    change (G.induce ((univ : Finset V) : Set V)).Connected
    rw [e]
    exact (CycleCut1491.full_iff G).2 hg
  by_cases he : S.card=k
  · have hmem : S∈family G S k := mem_family.mpr ⟨he,Subset.rfl,hS⟩
    have hpos := Finset.card_pos.mpr ⟨S,hmem⟩
    omega
  obtain ⟨v,_,hv,hV⟩ := grow G full (subset_univ S) hne (by simpa using (show S.card < Fintype.card V by omega)) hS
  have hi := Finset.card_insert_of_notMem hv
  have ih := growBound G hg (insert v S) (Finset.insert_nonempty v S) hV k (by omega) hk
  have hf : family G (insert v S) k ⊆ family G S k := by
    intro T hT
    obtain ⟨ht,hs,hc⟩ := mem_family.mp hT
    exact mem_family.mpr ⟨ht,(subset_insert v S).trans hs,hc⟩
  have her : C \ insert v S = (C \ S).erase v := by ext; simp [and_assoc,and_comm,and_left_comm]
  change k+1 ≤ (family G S k).card + S.card + (C \ S).card
  change k+1 ≤ (family G (insert v S) k).card + (insert v S).card + (C \ insert v S).card at ih
  rw [her] at ih
  by_cases hcut : v∈C
  · have hm : v∈C \ S := mem_sdiff.mpr ⟨hcut,hv⟩
    have hsub := card_le_card hf
    have hc := card_erase_add_one hm
    omega
  · have hn : v∉C \ S := fun h => hcut (mem_sdiff.mp h).1
    rw [erase_eq_of_notMem hn] at ih
    let U := (univ : Finset V).erase v
    have hconn : BipolarCut1491.Conn G U := by
      have hdel : (G.induce ({v}ᶜ : Set V)).Connected :=
        Classical.not_not.mp (fun h => hcut ((CycleCut1491.mem_cuts G v).mpr h))
      have e : (U : Set V) = {v}ᶜ := by ext; simp [U]
      change (G.induce (U : Set V)).Connected
      rw [e]
      exact hdel
    have hsU : S⊆U := fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),mem_univ _⟩
    have hu : k≤U.card := by simp [U,Finset.card_erase_of_mem]; omega
    obtain ⟨T,hsT,hTU,hT,hcT⟩ := extendTo G hconn hsU hne hS k hsk hu
    have hm : T∈family G S k := mem_family.mpr ⟨hT,hsT,hcT⟩
    have hm' : T∉family G (insert v S) k := by
      intro h
      have hvT := (mem_family.mp h).2.1 (mem_insert_self v S)
      exact (Finset.notMem_erase v univ) (hTU hvT)
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf,fun heq => hm' (heq ▸ hm)⟩)
    omega
termination_by k-S.card
decreasing_by omega
end RootGrow1525

theorem rooted_connected_sets_by_order_ge_terminal_prefix {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hg : G.Connected) (d : ℕ)
    (hd : 1 ≤ d) (hsmall : d < Fintype.card V) :
    let a := Fintype.card V - ((CycleCut1491.cuts G).erase r).card
    max 1 (a - d) ≤ connected_vertex_subset_count_through_set_of_card G {r} (Fintype.card V - d) := by
  classical
  let k := Fintype.card V-d
  have hs : 1≤k := by dsimp [k]; omega
  have hk : k<Fintype.card V := by dsimp [k]; omega
  have hS := BipolarCut1491.single G r
  have h₁ := RootGrow1525.growBound G hg {r} (singleton_nonempty _) hS k (by simpa using hs) hk
  have full : BipolarCut1491.Conn G (univ : Finset V) := by
    have e : ((univ : Finset V) : Set V) = Set.univ := by ext; simp
    change (G.induce ((univ : Finset V) : Set V)).Connected
    rw [e]
    exact (CycleCut1491.full_iff G).2 hg
  obtain ⟨T,hsub,_,hcard,hconn⟩ := RootGrow1525.extendTo G full (subset_univ {r}) (singleton_nonempty _) hS k
    (by simpa using hs) (by simpa using hk.le)
  have h₂ : 0 < (RootGrow1525.family G {r} k).card := card_pos.mpr ⟨T,RootGrow1525.mem_family.mpr ⟨hcard,hsub,hconn⟩⟩
  have her : CycleCut1491.cuts G \ {r} = (CycleCut1491.cuts G).erase r := by ext; simp [and_comm]
  rw [her,card_singleton] at h₁
  dsimp only
  rw [RootGrow1525.count_eq]
  change max 1 (Fintype.card V-((CycleCut1491.cuts G).erase r).card-d) ≤ (RootGrow1525.family G {r} k).card
  have hke : k=Fintype.card V-d := rfl
  omega
