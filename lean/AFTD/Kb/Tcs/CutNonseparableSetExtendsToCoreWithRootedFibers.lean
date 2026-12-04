import AFTD.Prelude
import AFTD.Kb.Tcs.CutBlockNonseparableInducedSet
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutVertexSplitPreservingConnectedMarkedSet
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff

/-!
# cut_nonseparable_set_extends_to_core_with_rooted_fibers

Topic: graphs   Node: c732d6007162

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Every nonseparable induced set lies in a larger such set that labels all vertices by a core root, with every edge between different labels confined to the core itself.
-/

section
namespace CutSeparator1491
open CycleCut1491 CycleCut1491.Word
variable {V : Type} [Fintype V] [DecidableEq V]

theorem grow (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r∉S)
    (sep : ∀ x ∈ S, ∀ y, y≠r → y ∉ S → ¬ G.Adj x y)
    (D : Fibers (G.induce {x | x∉S})) : ∃ E : Fibers G, E.core=D.core.map (valEmb S) := by
  classical
  let Rr : R S := ⟨r,hr⟩
  let f (v : V) : R S := if h:v∈S then Rr else ⟨v,h⟩
  let label (v : V) := (D.root (f v)).val
  have fstay (v : R S) : f v.val=v := by simp [f,v.property]
  have fcut (v : V) (hv : v∈S) : f v=Rr := by simp [f,hv]
  have trunk : f r=Rr := fstay Rr
  have embedded (z : R S) (h : z∈D.core) : z.val∈D.core.map (valEmb S) :=
    Finset.mem_map.mpr ⟨z,h,rfl⟩
  have outside (x y : V) (hx : x∈S) (hy : y∉S) (h : G.Adj x y) : y=r := by
    by_contra hne; exact sep x hx y hne hy h
  refine ⟨⟨D.core.map (valEmb S),(push_block G S D.core).mp D.block,label,?_,?_,?_⟩,rfl⟩
  · intro v; exact embedded _ (D.root_mem _)
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
    change (D.root (f z.val)).val=z.val
    rw [fstay,D.fixes _ hz]
  · intro x y h hne
    have neq : f x≠f y := fun e => hne (congrArg (fun z : R S => (D.root z).val) e)
    by_cases hx : x∈S
    · rw [fcut _ hx] at neq
      by_cases hy : y∈S
      · exact (neq (fcut _ hy).symm).elim
      · exact (neq (by rw [outside x y hx hy h,trunk])).elim
    · by_cases hy : y∈S
      · exact (neq (by rw [outside y x hy hx h.symm,trunk,fcut _ hy])).elim
      · let a : R S := ⟨x,hx⟩
        let b : R S := ⟨y,hy⟩
        have he : D.root a≠D.root b := by
          intro e; apply hne
          change (D.root (f a.val)).val=(D.root (f b.val)).val
          rw [fstay,fstay,e]
        have hh := D.cross a b h he
        exact ⟨embedded a hh.1,embedded b hh.2⟩

theorem extends_to_fibers {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (hU : Nonseparable G U) :
    ∃ E : Fibers G, U⊆E.core := by
  classical
  by_cases hd : ∀r:V,(G.induce ({r}ᶜ:Set V)).Connected
  · have hn := hU.1.trans (Finset.card_le_univ U)
    obtain ⟨D,e⟩ := identity_fibers G hg hn hd
    exact ⟨D,e ▸ Finset.subset_univ _⟩
  · push_neg at hd
    obtain ⟨r,hcut⟩ := hd
    have hdel : (G.induce (↑(U.erase r) : Set V)).Connected := by
      by_cases hh : r∈U
      · exact hU.2.2 r hh
      · rw [Finset.erase_eq_of_notMem hh]; exact hU.2.1
    have hu : (U.erase r).Nonempty := by
      have hh := hU.1
      apply Finset.card_pos.mp
      by_cases h : r∈U
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨S,hr,⟨a,ha⟩,hdis,_,hsep⟩ := protected_shores G r (U.erase r) hu (Finset.notMem_erase _ _) hdel hcut
    have hSU : Disjoint S U := Finset.disjoint_left.mpr (fun x hx hxU =>
      Finset.disjoint_left.mp hdis hx (Finset.mem_erase.mpr ⟨(fun h => hr (h ▸ hx)),hxU⟩))
    let H := legr G S r
    let K := regr G S r hr
    obtain ⟨e⟩ := glue_iso G S r hr hsep
    have hh := (graph_glue_rooted_set_connected_iff H.graph K.graph H.root K.root Set.univ (by trivial)).1
      ((full_iff _).2 (e.connected_iff.mpr hg))
    have hK : (G.induce {x | x∉S}).Connected := (full_iff K.graph).1 hh.2
    have hrestore := restore S U hSU
    have hlift : Nonseparable (G.induce {x | x∉S}) (lift S U) :=
      (push_block G S (lift S U)).mpr (hrestore.symm ▸ hU)
    have hlt : Fintype.card (R S) < Fintype.card V := Fintype.card_subtype_lt (p:=fun x => x∉S) (not_not.mpr ha)
    obtain ⟨D,hD⟩ := extends_to_fibers (G.induce {x | x∉S}) hK (lift S U) hlift
    obtain ⟨E,hE⟩ := grow G S r hr hsep D
    refine ⟨E,?_⟩
    rw [hE,←hrestore]
    exact Finset.map_subset_map.mpr hD
termination_by Fintype.card V
decreasing_by exact hlt

theorem maximal_fibers (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (hU : Nonseparable G U)
    (hmax : ∀ B : Finset V, U⊆B → Nonseparable G B → B=U) :
    ∃ label : V → V, (∀ v, label v∈U) ∧ (∀ v∈U,label v=v) ∧
      ∀ v w, G.Adj v w → label v≠label w → v∈U ∧ w∈U := by
  obtain ⟨E,hE⟩ := extends_to_fibers G hg U hU
  have he := hmax E.core hE E.block
  exact ⟨E.root,he ▸ E.root_mem,he ▸ E.fixes,he ▸ E.cross⟩
end CutSeparator1491
end

theorem cut_nonseparable_set_extends_to_core_with_rooted_fibers {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (U : Finset V) (hU : CutSeparator1491.Nonseparable G U) :
    ∃ E : CutSeparator1491.Fibers G, U⊆E.core := by exact CutSeparator1491.extends_to_fibers G hg U hU
