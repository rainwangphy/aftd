import AFTD.Prelude
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.Tcs.StCountSwap

/-!
# st_paired_border

Topic: graphs   Node: d4101b7e86df

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

On a finite simple path with distinct endpoints let B consist of internal vertices whose neighbor sets along the path are pairwise disjoint. Let A be any set containing both neighbors whenever it contains one neighbor of a vertex of B. Its intersection with the union of the path neighborhoods of B has even size.
-/

open SimpleGraph SimpleGraph.Walk

namespace STPin
variable {V : Type*} {G : SimpleGraph V} {x y : V}

def Border (P : G.Walk x y) (B : Set V) : Set V :=
  {v | ∃ b ∈ B, P.toSubgraph.Adj b v}

end STPin

theorem st_paired_border {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (B : Set V) (inside : ∀ b ∈ B, b ∈ P.support ∧ b ≠ x ∧ b ≠ y)
    (disj : ∀ b ∈ B, ∀ c ∈ B, ∀ v, P.toSubgraph.Adj b v → P.toSubgraph.Adj c v → b = c)
    (A : Set V) (closed : ∀ b ∈ B, ∀ u ∈ A, P.toSubgraph.Adj b u →
      ∀ v, P.toSubgraph.Adj b v → v ∈ A) :
    Even (A ∩ STPin.Border P B).ncard := by
  classical
  letI := Fintype.ofFinite V
  let L := A ∩ STPin.Border P B
  have cnt : STCount.total P.toSubgraph.Adj L B = L.ncard * 1 := by
    apply STCount.const
    intro a ha
    obtain ⟨b,hb,ha⟩ := ha.2
    have eq : {c | c ∈ B ∧ P.toSubgraph.Adj a c} = {b} := by
      ext c
      constructor
      · intro hc
        exact disj c hc.1 b hb a (show P.toSubgraph.Adj a c from hc.2).symm ha
      · rintro (rfl : c = b)
        exact ⟨hb,ha.symm⟩
    rw [eq,Set.ncard_singleton]
  rw [Nat.mul_one,st_count_swap P.toSubgraph.Adj (fun {_ _} h => h.symm)] at cnt
  change Even L.ncard
  rw [← cnt,STCount.as_sum]
  apply Finset.even_sum
  intro b hb
  obtain ⟨hb',bx,by'⟩ := inside b (Set.mem_toFinset.mp hb)
  have bB := Set.mem_toFinset.mp hb
  by_cases h : {a | a ∈ L ∧ P.toSubgraph.Adj b a}.Nonempty
  · obtain ⟨v,hv,he⟩ := h
    have eq : {a | a ∈ L ∧ P.toSubgraph.Adj b a} = {a | P.toSubgraph.Adj b a} :=
      Set.Subset.antisymm (fun _ ha => ha.2)
        (fun a ha => ⟨⟨closed b bB v hv.1 he a ha,b,bB,ha⟩,ha⟩)
    rw [eq,st_path_degrees xy P hp b hb',if_neg (not_or.mpr ⟨bx,by'⟩)]
    exact even_two
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
    exact Even.zero
