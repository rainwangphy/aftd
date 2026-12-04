import AFTD.Prelude
import AFTD.Kb.Tcs.CutOutsideComponentAttachesAtUniqueCoreVertex
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# cut_maximal_block_has_connected_fibers_and_exact_cut_ports

Topic: graphs   Node: 210ea786cdd3

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

At every maximal nonseparable block of a finite connected graph, the vertices partition into connected rooted fibers. Edges between fibers have both endpoints in the block, and a core vertex is a cut vertex exactly when its fiber has another vertex.
-/

section
namespace CutSeparator1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]
theorem delete_if_neighbors_together (G : SimpleGraph V) (hg : G.Connected) (r t : V) (ht : t≠r)
    (hh : ∀ y (ha : G.Adj y r), (G.induce ({r}ᶜ:Set V)).Reachable ⟨t,ht⟩ ⟨y,ha.ne⟩) :
    (G.induce ({r}ᶜ:Set V)).Connected := by
  let D := G.induce ({r}ᶜ:Set V)
  have push {x y : V} (w : G.Walk x y) (he : y=r) (hx : x≠r) : D.Reachable ⟨t,ht⟩ ⟨x,hx⟩ := by
    induction w with
    | nil => exact (hx he).elim
    | @cons a b c ha p ih =>
      by_cases hb : b=r
      · subst b; exact hh a ha
      · exact (ih he hb).trans (SimpleGraph.Adj.reachable (show D.Adj ⟨b,hb⟩ ⟨a,hx⟩ from ha.symm))
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨t,ht⟩,fun x => ?_⟩
  obtain ⟨p⟩ := hg x.val r
  exact push p rfl x.property

theorem fiber_cut_iff (G : SimpleGraph V) (hg : G.Connected) (B : Finset V) (hB : Nonseparable G B)
    (label : V → V) (fixed : ∀ v∈B,label v=v)
    (cross : ∀ x y,G.Adj x y → label x≠label y → x∈B ∧ y∈B)
    (u : V) (hu : u∈B) : u∈cuts G ↔ ∃ x, x≠u ∧ label x=u := by
  classical
  obtain ⟨t,ht,htu⟩ := B.exists_mem_ne hB.1 u
  constructor
  · intro hcut
    by_contra! no
    apply (mem_cuts G u).1 hcut
    apply delete_if_neighbors_together G hg u t htu
    intro y ha
    have hyB : y∈B := (cross y u ha (by rw [fixed _ hu]; exact no y ha.ne)).1
    have sub : (↑(B.erase u):Set V) ⊆ ({u}ᶜ:Set V) := fun x hx => (Finset.mem_erase.mp hx).1
    let f := G.induceHomOfLE sub
    exact ((hB.2.2 u hu) ⟨t,Finset.mem_erase.mpr ⟨htu,ht⟩⟩ ⟨y,Finset.mem_erase.mpr ⟨ha.ne,hyB⟩⟩).map f.toHom
  · rintro ⟨x,hxu,hx⟩
    apply (mem_cuts G u).2
    intro hc
    let D := G.induce ({u}ᶜ:Set V)
    have stays {a b : ({u}ᶜ:Set V)} (w : D.Walk a b) (h : label a.val=u) : label b.val=u := by
      induction w with
      | nil => exact h
      | @cons a b c ha p ih =>
        apply ih
        by_contra hb
        have left := (cross a.val b.val ha (fun e => hb (e ▸ h))).1
        exact a.property ((fixed _ left).symm.trans h)
    obtain ⟨w⟩ := hc (⟨x,hxu⟩ : ({u}ᶜ:Set V)) ⟨t,htu⟩
    exact htu ((fixed t ht).symm.trans (stays w hx))

theorem maximal_core_structure (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → Nonseparable G D → D=B) :
    ∃ label : V → V, (∀ x, label x∈B) ∧ (∀ u∈B,label u=u) ∧
      (∀ u∈B,(G.induce {x | label x=u}).Connected) ∧
      (∀ x y, G.Adj x y → label x≠label y → x∈B ∧ y∈B) ∧
      (∀ u∈B, u∈cuts G ↔ ∃ x, x≠u ∧ label x=u) := by
  obtain ⟨f,hm,hf,hc,hx⟩ := maximal_connected_fibers G hg B hB hmax
  exact ⟨f,hm,hf,hc,hx,fiber_cut_iff G hg B hB f hf hx⟩
end CutSeparator1491
end

theorem cut_maximal_block_has_connected_fibers_and_exact_cut_ports {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (B : Finset V)
    (hB : CutSeparator1491.Nonseparable G B) (hmax : ∀ D : Finset V, B⊆D → CutSeparator1491.Nonseparable G D → D=B) :
    ∃ label : V → V, (∀ x, label x∈B) ∧ (∀ u∈B,label u=u) ∧
      (∀ u∈B,(G.induce {x | label x=u}).Connected) ∧
      (∀ x y, G.Adj x y → label x≠label y → x∈B ∧ y∈B) ∧
      (∀ u∈B, u∈CycleCut1491.cuts G ↔ ∃ x, x≠u ∧ label x=u) := by exact CutSeparator1491.maximal_core_structure G hg B hB hmax
