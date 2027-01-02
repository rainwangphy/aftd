import AFTD.Prelude
import AFTD.Kb.Tcs.StFlexibleGapCount
import AFTD.Kb.Tcs.StLockedPathUnique
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.Tcs.StCountSwap

/-!
# st_flexible_rigidity

Topic: graphs   Node: 9c2e73002d09

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P be a finite simple path between distinct x and y. Take disjoint sets K,L of its vertices with both ends in K, and no path edge between vertices outside K. Let D satisfy STPin.Allowed P D and require each D chord to touch L. Assume STFlex.Separate P K L D. Thus for every nonempty set of positions outside K and L there is an odd path cut into some A contained in K that is closed under sharing neighbors in L or the exterior via path or D edges. Any simple path between the same ends containing K and L, using only path or D edges and no longer than P must have the same ordered support as P.
-/

open SimpleGraph SimpleGraph.Walk STCount
open scoped Classical

namespace STFlex

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

def Separate (P : G.Walk x y) (K L : Set V) (D : V → V → Prop) : Prop :=
  ∀ J ⊆ {v | v ∈ P.support} \ (K ∪ L), J.Nonempty →
    ∃ A ⊆ K, Odd (STCount.total P.toSubgraph.Adj J A) ∧
      ∀ t, (t ∈ L ∨ t ∉ P.support) →
        ∀ a ∈ A, (P.toSubgraph.Adj t a ∨ D t a) →
          ∀ b ∈ K, (P.toSubgraph.Adj t b ∨ D t b) → b ∈ A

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

end STFlex

theorem st_flexible_rigidity {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (K L : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (hl : L ⊆ {v | v ∈ P.support} \ K)
    (ind : ∀ a ∉ K, ∀ b ∉ K, ¬ P.toSubgraph.Adj a b)
    (D : V → V → Prop) (ok : STPin.Allowed P D)
    (chord : ∀ u ∈ P.support, ∀ v ∈ P.support, D u v → u ∈ L ∨ v ∈ L)
    (sep : STFlex.Separate P K L D)
    (Q : G.Walk x y) (hq : Q.IsPath) (all : ∀ a ∈ K ∪ L, a ∈ Q.support)
    (steps : ∀ ⦃u v⦄, Q.toSubgraph.Adj u v → P.toSubgraph.Adj u v ∨ D u v)
    (short : Q.length ≤ P.length) : Q.support = P.support := by
  classical
  have cov : ∀ a ∈ K, a ∈ Q.support := fun a ha => all a (Or.inl ha)
  have nL : ∀ a ∈ K, a ∉ L := fun _ ha h => (hl h).2 ha
  have fixed : ∀ u ∈ P.support, u ∉ L → ∀ v ∈ K, Q.toSubgraph.Adj u v → P.toSubgraph.Adj u v :=
    fun u hu nu v hv h => (steps h).resolve_right
      (fun d => (chord u hu v (hk v hv) d).elim nu (nL v hv))
  let S := {a | a ∈ P.support}
  let W := {a | a ∈ Q.support}
  let B := S \ K
  let T := W \ K
  have ks : K ⊆ S := fun a h => hk a h
  have kw : K ⊆ W := fun a h => cov a h
  have small : T.ncard ≤ B.ncard := by
    have a := Set.ncard_sdiff_add_ncard_of_subset ks
    have b := Set.ncard_sdiff_add_ncard_of_subset kw
    have c : S.ncard = P.length + 1 := STFlex.size P hp
    have d : W.ncard = Q.length + 1 := STFlex.size Q hq
    dsimp only [T,B]
    omega
  have bound (k) (h : k ∈ K) :
      {a | a ∈ B ∧ P.toSubgraph.Adj k a}.ncard ≤ {a | a ∈ T ∧ Q.toSubgraph.Adj k a}.ncard := by
    have sub : {a | a ∈ K ∧ Q.toSubgraph.Adj k a} ⊆ {a | a ∈ K ∧ P.toSubgraph.Adj k a} :=
      fun a ha => ⟨ha.1,fixed k (hk k h) (nL k h) a ha.1 ha.2⟩
    have h1 := STFlex.halves P K k
    have h2 := STFlex.halves Q K k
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
  have keep : ∀ b ∈ B ∩ T, b ∉ L → ∀ a ∈ K, Q.toSubgraph.Adj b a → P.toSubgraph.Adj b a :=
    fun b hb => fixed b hb.1.1
  obtain ⟨full,cut⟩ := st_flexible_gap_count P.toSubgraph.Adj Q.toSubgraph.Adj
    (fun {_ _} h => h.symm) (fun {_ _} h => h.symm) K B T L bound old cap keep small
  have lt : L ⊆ T := fun a ha => ⟨all a (Or.inr ha),(hl ha).2⟩
  have contained : B ⊆ T := by
    intro b hb
    by_contra ht
    have sub : B \ T ⊆ S \ (K ∪ L) := fun a h =>
      ⟨h.1.1,fun u => u.elim h.1.2 (fun ha => h.2 (lt ha))⟩
    obtain ⟨A,ak,odd,cl⟩ := sep (B \ T) sub ⟨b,hb,ht⟩
    have split : B \ (T \ L) = (B \ T) ∪ L := by
      have lb : L ⊆ B := hl
      exact Set.ext fun a => by simp only [Set.mem_sdiff,Set.mem_union]; have imp : a ∈ L → a ∈ B := fun h => lb h; tauto
    have d : Disjoint (B \ T) L := Set.disjoint_left.mpr fun _ h h' => h.2 (lt h')
    have e := cut A ak
    rw [split,STCount.add P.toSubgraph.Adj _ _ _ d] at e
    have extra := STFlex.paired P L A K ak (fun t h => old t (hl h))
      (fun t h a ha ea c hc ec => cl t (Or.inl h) a ha (Or.inl ea) c hc (Or.inl ec))
    have bad := odd.add_even extra
    rw [e] at bad
    apply Nat.not_even_iff_odd.mpr bad
    refine STFlex.paired Q (T \ (B \ L)) A K ak (fun t h => full t h.1) ?_
    intro t h a ha ea c hc ec
    have tag : t ∈ L ∨ t ∉ P.support :=
      or_iff_not_imp_left.mpr fun nl hs => h.2 ⟨⟨hs,h.1.2⟩,nl⟩
    exact cl t tag a ha (steps ea) c hc (steps ec)
  refine st_locked_path_unique xy P hp D ok Q hq ?_ steps short
  intro a ha
  by_cases h : a ∈ K
  · exact cov a h
  exact (contained (show a ∈ B from ⟨ha,h⟩)).1
