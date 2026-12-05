import AFTD.Prelude
import AFTD.Kb.Tcs.CutIntrinsicNumberedCoreConnected
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.CutTerminalCorePresentationFromIntrinsicFibers
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# cut_intrinsic_fiber_isomorphic_terminal_prefix

Topic: graphs   Node: 6508f56e0cc4

Provenance: helper lemma. Finite rooted-fiber reconstruction toward OP-2743, arXiv:2612.00029.

If a rooted fiber is isomorphic to a terminal prefix and different fibers meet only in core edges, that prefix embeds into the ambient graph and its interior has no outside neighbors.
-/

section
namespace CutIntrinsic1491
open CycleCut1491 CycleCut1491.Word CutRootTransfer1491 BlockGraft1491
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def fiber (G : SimpleGraph V) (f : V → V) (u : V) (hu : f u=u) : RootedGraph where
  V := {x : V // f x=u}
  graph := G.induce {x | f x=u}
  root := ⟨u,hu⟩

def Covered {G : SimpleGraph V} (P : Pendant G) (f : V → V) (u : V) : Prop :=
  P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root=u ∧
    ∀ v,(∃ w,P.embedding w=v) ↔ f v=u

theorem realizes {G : SimpleGraph V} (U : Finset V) (f : V → V) (hf : ∀v∈U,f v=v)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U) (u : V) (hu : u∈U)
    (a l : ℕ) (ha : 2 ≤ a)
    (e : (terminalPrefix a ha l).graph ≃g (fiber G f u (hf _ hu)).graph)
    (hr : (e (terminalPrefix a ha l).root).val=u) : ∃ P : Pendant G, Covered P f u := by
  let emb : (terminalPrefix a ha l).graph ↪g G :=
    {toFun := fun w => (e w).val, inj' := fun _ _ h => e.injective (Subtype.ext h), map_rel_iff' := e.map_rel_iff}
  have label (w) : f (emb w)=u := (e w).property
  have cover (v) : (∃ w,emb w=v) ↔ f v=u := by
    constructor
    · rintro ⟨w,rfl⟩; exact label w
    · intro h; obtain ⟨w,hw⟩ := e.surjective ⟨v,h⟩; exact ⟨w,congrArg Subtype.val hw⟩
  have bound (w) (hw : w≠(terminalPrefix a ha l).root) (y) (he : G.Adj (emb w) y) : ∃z,emb z=y := by
    apply (cover y).2
    by_contra ne
    have hx := (cross _ _ he (fun h => ne (h.symm.trans (label w)))).1
    have eq : emb w=u := (hf _ hx).symm.trans (label w)
    exact hw (emb.injective (eq.trans hr.symm))
  exact ⟨⟨a,l,ha,emb,bound⟩,hr,cover⟩

theorem inward_valid {G : SimpleGraph V} (hg : G.Connected) (P : Pendant G)
    (U : Finset V) (f : V → V) (hcard : 3 ≤ (U ∩ cuts G).card)
    (hB : (G.induce (U:Set V)).Connected) (hdel : ∀v∈U,(G.induce (↑(U.erase v):Set V)).Connected)
    (hm : ∀ v,f v∈U) (hf : ∀ v∈U,f v=v) (hc : ∀ u∈U,(G.induce {x | f x=u}).Connected)
    (cross : ∀ x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U) :
    let t := f (P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root)
    valid (fiber G f t (hf _ (hm _))) := by
  let T := terminalPrefix P.gadgetOrder P.hsize P.bridgeLength
  let t := f (P.embedding T.root)
  have cap : ∀w,P.embedding w∈U → w=T.root := by
    obtain inside|touch := core_inside_or_touches_at_root P.embedding T.root U hB hdel P.boundary
    · have h := slim_prefix P.gadgetOrder P.bridgeLength P.hsize G hg P.embedding P.boundary U hB hdel inside
      omega
    · exact touch
  have same (z : T.V) : f (P.embedding z)=t :=
    in_fiber P.embedding T.root (folds_valid _ (start_valid _ P.hsize).1 _).1.1 U f cross cap z
  obtain ⟨w,hw⟩ := (folds_valid (first _ P.hsize) (start_valid _ P.hsize).1 (List.replicate P.bridgeLength bridge)).1.2
  refine ⟨hc _ (hm _),?_⟩
  by_cases h : P.embedding w=t
  · exact ⟨⟨P.embedding T.root,rfl⟩,fun he => hw (P.embedding.injective (h.trans (congrArg Subtype.val he).symm))⟩
  · exact ⟨⟨P.embedding w,same w⟩,fun he => h (congrArg Subtype.val he)⟩

end CutIntrinsic1491
end

theorem cut_intrinsic_fiber_isomorphic_terminal_prefix {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (U : Finset V) (f : V → V) (hf : ∀v∈U, f v = v)
    (cross : ∀x y, G.Adj x y → f x ≠ f y → x∈U ∧ y∈U) (u : V) (hu : u∈U)
    (a l : ℕ) (ha : 2 ≤ a)
    (e : (CutRootTransfer1491.terminalPrefix a ha l).graph ≃g G.induce {x | f x = u})
    (hr : (e (CutRootTransfer1491.terminalPrefix a ha l).root).val = u) :
    ∃ P : CutRootTransfer1491.Pendant G,
      P.embedding (CutRootTransfer1491.terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root = u ∧
      ∀v, (∃w, P.embedding w = v) ↔ f v = u := by obtain ⟨P, h⟩ := CutIntrinsic1491.realizes U f hf cross u hu a l ha e hr; exact ⟨P, h.1, h.2⟩
