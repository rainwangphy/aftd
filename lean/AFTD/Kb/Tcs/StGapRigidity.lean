import AFTD.Prelude
import AFTD.Kb.Tcs.StGapCount
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.Tcs.StSpineUnique
import AFTD.Kb.Tcs.StCountSwap

/-!
# st_gap_rigidity

Topic: graphs   Node: 2d11dacd572a

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let K contain both ends of a finite induced path P and all but an independent set of its positions. Allow exterior contacts D. Suppose for each nonempty subset J of optional positions there is a subset A of K closed under sharing an exterior D-neighbor within K, with oddly many path edges between J and A. Every path Q between the same ends containing K, using only allowed contacts from exterior vertices to K, and no longer than P has exactly the same ordered support as P.
-/

open SimpleGraph SimpleGraph.Walk STCount
open scoped Classical

namespace STCount

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

def Separate (P : G.Walk x y) (K : Set V) (D : V → V → Prop) : Prop :=
  ∀ J ⊆ {v | v ∈ P.support} \ K, J.Nonempty →
    ∃ A ⊆ K, Odd (STCount.total P.toSubgraph.Adj J A) ∧
      ∀ t ∉ P.support, ∀ a ∈ A, D t a → ∀ b ∈ K, D t b → b ∈ A

private lemma halves (P : G.Walk x y) (K : Set V) (k : V) :
    {a | a ∈ K ∧ P.toSubgraph.Adj k a}.ncard +
      {a | a ∈ {a | a ∈ P.support} \ K ∧ P.toSubgraph.Adj k a}.ncard =
        {a | P.toSubgraph.Adj k a}.ncard := by
  rw [← Set.ncard_union_eq (by rw [Set.disjoint_left]; exact fun _ h g => g.1.2 h.1)]
  congr 1
  ext a
  constructor
  · rintro (h|h) <;> exact h.2
  · intro h
    change P.toSubgraph.Adj k a at h
    by_cases ha : a ∈ K
    · exact Or.inl ⟨ha,h⟩
    · exact Or.inr ⟨⟨mem_support_of_adj_toSubgraph h.symm,ha⟩,h⟩

private lemma size (P : G.Walk x y) (hp : P.IsPath) :
    {a | a ∈ P.support}.ncard = P.length + 1 := by
  have e : {a | a ∈ P.support} = (↑P.support.toFinset : Set V) := by ext; simp
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup hp.support_nodup,P.length_support]

private lemma paired (Q : G.Walk x y) (U A K : Set V) (ak : A ⊆ K)
    (full : ∀ t ∈ U, {a | a ∈ K ∧ Q.toSubgraph.Adj t a}.ncard = 2)
    (cl : ∀ t ∈ U, ∀ a ∈ A, Q.toSubgraph.Adj t a → ∀ b ∈ K, Q.toSubgraph.Adj t b → b ∈ A) :
    Even (STCount.total Q.toSubgraph.Adj U A) := by
  rw [as_sum]
  apply Finset.even_sum
  intro t ht
  have hu := Set.mem_toFinset.mp ht
  by_cases h : {a | a ∈ A ∧ Q.toSubgraph.Adj t a}.Nonempty
  · obtain ⟨a,ha,ea⟩ := h
    have e : {b | b ∈ A ∧ Q.toSubgraph.Adj t b} = {b | b ∈ K ∧ Q.toSubgraph.Adj t b} :=
      Set.Subset.antisymm (fun b hb => ⟨ak hb.1,hb.2⟩)
        (fun b hb => ⟨cl t hu a ha ea b hb.1 hb.2,hb.2⟩)
    rw [e,full t hu]
    exact even_two
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
    exact Even.zero

end STCount

theorem st_gap_rigidity {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (K : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (ind : ∀ a ∉ K, ∀ b ∉ K, ¬ P.toSubgraph.Adj a b)
    (D : V → V → Prop) (sep : STCount.Separate P K D)
    (Q : G.Walk x y) (hq : Q.IsPath) (cov : ∀ a ∈ K, a ∈ Q.support)
    (extra : ∀ t ∉ P.support, ∀ a ∈ K, Q.toSubgraph.Adj t a → D t a)
    (short : Q.length ≤ P.length) : Q.support = P.support := by
  classical
  let S := {a | a ∈ P.support}
  let W := {a | a ∈ Q.support}
  let B := S \ K
  let T := W \ K
  have ks : K ⊆ S := fun a h => hk a h
  have kw : K ⊆ W := fun a h => cov a h
  have small : T.ncard ≤ B.ncard := by
    have a := Set.ncard_sdiff_add_ncard_of_subset ks
    have b := Set.ncard_sdiff_add_ncard_of_subset kw
    have c : S.ncard = P.length + 1 := STCount.size P hp
    have d : W.ncard = Q.length + 1 := STCount.size Q hq
    dsimp only [T,B]
    omega
  have bound (k) (h : k ∈ K) :
      {a | a ∈ B ∧ P.toSubgraph.Adj k a}.ncard ≤ {a | a ∈ T ∧ Q.toSubgraph.Adj k a}.ncard := by
    have sub : {a | a ∈ K ∧ Q.toSubgraph.Adj k a} ⊆ {a | a ∈ K ∧ P.toSubgraph.Adj k a} :=
      fun a ha => ⟨ha.1,hi k (hk k h) a (hk a ha.1) (Q.toSubgraph.adj_sub ha.2)⟩
    have h1 := STCount.halves P K k
    have h2 := STCount.halves Q K k
    rw [st_path_degrees xy P hp _ (hk k h)] at h1
    rw [st_path_degrees xy Q hq _ (cov k h)] at h2
    have le := Set.ncard_le_ncard sub
    exact Nat.le_of_add_le_add_left (by
      exact (Nat.add_le_add_right le _).trans (h1.trans h2.symm).le)
  have internal (b) (hb : b ∉ K) : ¬ (b = x ∨ b = y) := by
    rintro (rfl|rfl) <;> contradiction
  have old (b) (hb : b ∈ B) : {k | k ∈ K ∧ P.toSubgraph.Adj b k}.ncard = 2 := by
    have e : {k | k ∈ K ∧ P.toSubgraph.Adj b k} = {k | P.toSubgraph.Adj b k} :=
      Set.Subset.antisymm (fun _ h => h.2)
        (fun a h => ⟨by by_contra ha; exact ind b hb.2 a ha h,h⟩)
    rw [e,st_path_degrees xy P hp b hb.1,if_neg (internal b hb.2)]
  have cap (b) (hb : b ∈ T) : {k | k ∈ K ∧ Q.toSubgraph.Adj b k}.ncard ≤ 2 := by
    have le : {k | k ∈ K ∧ Q.toSubgraph.Adj b k} ⊆ {k | Q.toSubgraph.Adj b k} := fun _ h => h.2
    exact (Set.ncard_le_ncard le).trans (by rw [st_path_degrees xy Q hq b hb.1,
      if_neg (internal b hb.2)])
  have keep : ∀ b ∈ B ∩ T, ∀ a ∈ K, Q.toSubgraph.Adj b a → P.toSubgraph.Adj b a :=
    fun b hb a ha h => hi b hb.1.1 a (hk a ha) (Q.toSubgraph.adj_sub h)
  obtain ⟨full,cut⟩ := st_gap_count P.toSubgraph.Adj Q.toSubgraph.Adj
    (fun {_ _} h => h.symm) (fun {_ _} h => h.symm) K B T bound old cap keep small
  have contained : B ⊆ T := by
    intro b hb
    by_contra ht
    obtain ⟨A,ak,odd,cl⟩ := sep (B \ T) (fun _ h => h.1) ⟨b,hb,ht⟩
    rw [cut A ak] at odd
    apply (Nat.not_even_iff_odd.mpr odd)
    refine STCount.paired Q (T \ B) A K ak (fun t h => full t h.1) ?_
    intro t h a ha ea c hc ec
    have nt : t ∉ P.support := fun h' => h.2 ⟨h',h.1.2⟩
    exact cl t nt a ha (extra t nt a (ak ha) ea) c hc (extra t nt c hc ec)
  have e : B = T := Set.eq_of_subset_of_ncard_le contained small
  have sub (a : V) (ha : a ∈ Q.support) : a ∈ P.support := by
    by_cases h : a ∈ K
    · exact hk a h
    · exact (show a ∈ B from e.symm ▸ (show a ∈ T from ⟨ha,h⟩)).1
  apply st_spine_unique P hp Q.support hq.support_nodup
  · exact Q.isChain_adj_support.imp_of_mem_imp (fun a b ha hb => hi a (sub a ha) b (sub b hb))
  · rw [List.head?_eq_some_head Q.support_ne_nil,Q.head_support]
  · rw [List.getLast?_eq_some_getLast Q.support_ne_nil,Q.getLast_support]
