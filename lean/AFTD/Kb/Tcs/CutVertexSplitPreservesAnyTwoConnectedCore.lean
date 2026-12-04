import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSplitPreservingConnectedMarkedSet
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# cut_vertex_split_preserves_any_two_connected_core

Topic: graphs   Node: 06815c8b681c

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

At every cut vertex one may peel a full connected component disjoint from any prescribed nonseparable induced core of order at least two, including when the cut vertex lies inside the core.
-/

section
namespace CutSeparator1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem protect_core (G : SimpleGraph V) (B : Finset V) (hb : 2 ≤ B.card)
    (hc : (G.induce (B : Set V)).Connected)
    (hd : ∀ x ∈ B, (G.induce (↑(B.erase x) : Set V)).Connected)
    (r : V) (hg : G.Connected) (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ (S : Finset V) (hr : r∉S), S.Nonempty ∧ Disjoint S B ∧ (G.induce (S : Set V)).Connected ∧
      valid (legr G S r) ∧ valid (regr G S r hr) ∧
      Fintype.card (legr G S r).V < Fintype.card V ∧ Fintype.card (regr G S r hr).V < Fintype.card V ∧
      Nonempty (G ≃g graph_glue_at_root (legr G S r).graph (regr G S r hr).graph
        (legr G S r).root (regr G S r hr).root) := by
  classical
  have hu : (B.erase r).Nonempty := by
    apply Finset.card_pos.mp
    by_cases h : r∈B
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hU : (G.induce (↑(B.erase r) : Set V)).Connected := by
    by_cases h : r∈B
    · exact hd r h
    · rwa [Finset.erase_eq_of_notMem h]
  obtain ⟨S,hr,hS,hdis,hconn,hH,hK,sm,sk,e⟩ := protected_split G r hg (B.erase r) hu (Finset.notMem_erase _ _) hU hcut
  have hd' : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    have hh : x≠r := fun e => hr (e ▸ hx)
    exact Finset.disjoint_left.mp hdis hx (Finset.mem_erase.mpr ⟨hh,hxB⟩)
  exact ⟨S,hr,hS,hd',hconn,hH,hK,sm,sk,e⟩
end CutSeparator1491
end

theorem cut_vertex_split_preserves_any_two_connected_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (hb : 2 ≤ B.card)
    (hc : (G.induce (B : Set V)).Connected)
    (hd : ∀ x ∈ B, (G.induce (↑(B.erase x) : Set V)).Connected)
    (r : V) (hg : G.Connected) (hcut : ¬(G.induce ({r}ᶜ : Set V)).Connected) :
    ∃ (S : Finset V) (hr : r∉S), S.Nonempty ∧ Disjoint S B ∧ (G.induce (S : Set V)).Connected ∧
      CycleCut1491.Word.valid (CutSeparator1491.legr G S r) ∧ CycleCut1491.Word.valid (CutSeparator1491.regr G S r hr) ∧
      Fintype.card (CutSeparator1491.legr G S r).V < Fintype.card V ∧ Fintype.card (CutSeparator1491.regr G S r hr).V < Fintype.card V ∧
      Nonempty (G ≃g graph_glue_at_root (CutSeparator1491.legr G S r).graph (CutSeparator1491.regr G S r hr).graph
        (CutSeparator1491.legr G S r).root (CutSeparator1491.regr G S r hr).root) := by exact CutSeparator1491.protect_core G B hb hc hd r hg hcut
