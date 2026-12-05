import AFTD.Prelude
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.CutTerminalCorePresentationFromIntrinsicFibers
import AFTD.Kb.Tcs.G

/-!
# cut_intrinsic_numbered_core_connected

Topic: graphs   Node: 294e21eb3202

Provenance: helper lemma. Finite rooted-fiber reconstruction toward OP-2743, arXiv:2612.00029.

A connected induced core whose one-vertex deletions are connected can be relabeled on a finite ordinal while preserving those properties.
-/

section
namespace CutIntrinsic1491
open CycleCut1491 CutRootTransfer1491 BlockGraft1491
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def vertex (U : Finset V) (i : Fin U.card) : V := (U.equivFin.symm i).val

noncomputable def number (U : Finset V) (v : V) (hv : v∈U) : Fin U.card := U.equivFin ⟨v,hv⟩
theorem repr (U : Finset V) (v : V) (hv : v∈U) : vertex U (number U v hv)=v := by simp [vertex,number]
theorem member (U : Finset V) (i : Fin U.card) : vertex U i∈U := (U.equivFin.symm i).property

theorem index_inj (U : Finset V) : Function.Injective (vertex U) := by
  intro i j he
  exact U.equivFin.symm.injective (Subtype.ext he)

noncomputable def indexed (G : SimpleGraph V) (U : Finset V) : SimpleGraph (Fin U.card) :=
  G.comap (vertex U)

noncomputable def system (G : SimpleGraph V) (U : Finset V) (f : V → V) (hm : ∀v,f v∈U)
    (hf : ∀v∈U,f v=v) (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U) : System G (indexed G U) where
  core := SimpleGraph.Embedding.comap ⟨vertex U,index_inj U⟩ G
  label := fun x => number U (f x) (hm x)
  fixed := by
    intro i
    apply index_inj U
    rw [repr]; exact hf _ (member U i)
  cross := by
    intro x y he hn
    have hne : f x≠f y := fun eq => hn (by apply index_inj U; simpa only [repr] using eq)
    obtain ⟨hx,hy⟩ := cross x y he hne
    exact ⟨(repr _ _ _).trans (hf _ hx) |>.symm,(repr _ _ _).trans (hf _ hy) |>.symm⟩

theorem indexed_conn (G : SimpleGraph V) (U : Finset V) (hc : (G.induce (U:Set V)).Connected) :
    (indexed G U).Connected := by
  let e : indexed G U ≃g G.induce (U:Set V) :=
    {toEquiv:=U.equivFin.symm, map_rel_iff':=Iff.rfl}
  exact e.connected_iff.mpr hc

theorem indexed_delete (G : SimpleGraph V) (U : Finset V)
    (hd : ∀v∈U,(G.induce (↑(U.erase v):Set V)).Connected) (i : Fin U.card) :
    ((indexed G U).induce ({i}ᶜ:Set (Fin U.card))).Connected := by
  let u := vertex U i
  let X := ({i}ᶜ:Set (Fin U.card))
  let Y := (↑(U.erase u):Set V)
  let g (j : X) : Y := ⟨vertex U j.val,Finset.mem_erase.mpr ⟨fun h => j.property (index_inj U h),member U _⟩⟩
  have bj : Function.Bijective g := by
    constructor
    · exact fun _ _ h => Subtype.ext (index_inj U (congrArg (fun y : Y => y.val) h))
    · intro v
      obtain ⟨hne,hv⟩ := Finset.mem_erase.mp v.property
      let j := number U v.val hv
      have he : vertex U j=v.val := repr U _ hv
      refine ⟨⟨j,fun hh => hne (he.symm.trans (congrArg (vertex U) hh))⟩,Subtype.ext he⟩
  let e : (indexed G U).induce X ≃g G.induce Y :=
    {toEquiv:=Equiv.ofBijective g bj,map_rel_iff':=Iff.rfl}
  exact e.connected_iff.mpr (hd u (member U _))
end CutIntrinsic1491
end

theorem cut_intrinsic_numbered_core_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hU : (G.induce (U : Set V)).Connected)
    (hd : ∀v∈U, (G.induce (↑(U.erase v) : Set V)).Connected) :
    ∃ B : SimpleGraph (Fin U.card), B.Connected ∧
      (∀ i : Fin U.card, (B.induce ({i}ᶜ : Set (Fin U.card))).Connected) := by exact ⟨CutIntrinsic1491.indexed G U, CutIntrinsic1491.indexed_conn G U hU, CutIntrinsic1491.indexed_delete G U hd⟩
