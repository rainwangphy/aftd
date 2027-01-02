import AFTD.Prelude
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.Tcs.StSpineUnique

/-!
# st_locked_path_unique

Topic: graphs   Node: a8c183125530

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P be a simple path with distinct ends x,y in a finite graph and D a symmetric relation satisfying STPin.Allowed P D. Its edges are graph edges outside the path, exclude xy, and each of its chords on the path has an endpoint whose path neighbors have no D chord. Let Q be another simple path with the same ends, visiting all vertices of P, using only path edges or D, and no longer than P. Then its ordered support equals that of P.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

namespace STPin
variable {V : Type*} {G : SimpleGraph V} {x y : V}

def Locked (P : G.Walk x y) (D : V → V → Prop) (a : V) : Prop :=
  ∀ b, P.toSubgraph.Adj a b → ∀ c ∈ P.support, ¬D b c

def Allowed (P : G.Walk x y) (D : V → V → Prop) : Prop :=
  (∀ ⦃u v⦄, D u v → D v u) ∧
  (∀ ⦃u v⦄, D u v → G.Adj u v ∧ ¬ P.toSubgraph.Adj u v) ∧
  ¬ D x y ∧ (∀ u ∈ P.support, ∀ v ∈ P.support, D u v → Locked P D u ∨ Locked P D v)

lemma chain (P : G.Walk x y) : P.support.IsChain P.toSubgraph.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [P.length_support] at hi
  rw [← P.getVert_eq_support_getElem (by omega : i ≤ P.length),
    ← P.getVert_eq_support_getElem (by omega : i+1 ≤ P.length)]
  exact P.toSubgraph_adj_getVert (by omega)

end STPin

theorem st_locked_path_unique {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (D : V → V → Prop) (ok : STPin.Allowed P D)
    (Q : G.Walk x y) (hq : Q.IsPath) (cover : ∀ a ∈ P.support, a ∈ Q.support)
    (steps : ∀ ⦃u v⦄, Q.toSubgraph.Adj u v → P.toSubgraph.Adj u v ∨ D u v)
    (short : Q.length ≤ P.length) : Q.support = P.support := by
  classical
  have eq : P.support.toFinset = Q.support.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun a ha =>
      List.mem_toFinset.mpr (cover a (List.mem_toFinset.mp ha))) ?_
    rwa [List.toFinset_card_of_nodup hp.support_nodup,
      List.toFinset_card_of_nodup hq.support_nodup, length_support, length_support,
      Nat.add_le_add_iff_right]
  have incl (a : V) (h : a ∈ Q.support) : a ∈ P.support :=
    List.mem_toFinset.mp (eq.symm ▸ (List.mem_toFinset.mpr h))
  let N := fun (W : G.Walk x y) (a : V) => {u | W.toSubgraph.Adj a u}
  have size (b : V) (hb : b ∈ P.support) : (N P b).ncard = (N Q b).ncard :=
    (st_path_degrees xy P hp b hb).trans (st_path_degrees xy Q hq b (cover b hb)).symm
  have locked (a : V) (ha : a ∈ P.support) (h : STPin.Locked P D a) : N P a = N Q a := by
    apply Set.eq_of_subset_of_ncard_le _ (size a ha).ge
    intro b hb
    change P.toSubgraph.Adj a b at hb
    have sub : N Q b ⊆ N P b := by
      intro c hc
      change Q.toSubgraph.Adj b c at hc
      exact (steps hc).resolve_right
        (h b hb c (incl c (mem_support_of_adj_toSubgraph hc.symm)))
    have e := Set.eq_of_subset_of_ncard_le sub (size b (mem_support_of_adj_toSubgraph hb.symm)).le
    have q : Q.toSubgraph.Adj b a := show a ∈ N Q b from e.symm ▸ (show a ∈ N P b from hb.symm)
    exact q.symm
  have reuse : ∀ ⦃a b⦄, Q.toSubgraph.Adj a b → P.toSubgraph.Adj a b := by
    intro a b h
    have ha := incl a (mem_support_of_adj_toSubgraph h)
    have hb := incl b (mem_support_of_adj_toSubgraph h.symm)
    rcases steps h with hp | hd
    · exact hp
    rcases ok.2.2.2 a ha b hb hd with hu | hv
    · exact show b ∈ N P a by rw [locked a ha hu]; exact h
    · have e : a ∈ N P b := by rw [locked b hb hv]; exact h.symm
      exact (show P.toSubgraph.Adj b a from e).symm
  exact st_spine_unique P hp Q.support hq.support_nodup ((STPin.chain Q).imp reuse)
    (by rw [List.head?_eq_some_head Q.support_ne_nil,Q.head_support])
    (by rw [List.getLast?_eq_some_getLast Q.support_ne_nil,Q.getLast_support])
