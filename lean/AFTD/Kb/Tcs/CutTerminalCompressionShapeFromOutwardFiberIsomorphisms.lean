import AFTD.Prelude
import AFTD.Kb.Tcs.CutIntrinsicNumberedCoreConnected
import AFTD.Kb.Tcs.CutIntrinsicFiberIsomorphicTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.CutTerminalCorePresentationFromIntrinsicFibers
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# cut_terminal_compression_shape_from_outward_fiber_isomorphisms

Topic: graphs   Node: 1012e33b30f1

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A branching block partition has the required compression presentation if all its outward cut-vertex fibers are rooted terminal gadgets followed by bridges. The inward fiber can be taken unchanged as the exterior. Maximum terminal prefix selection supplies the dominance inequalities automatically.
-/

section
namespace CutIntrinsic1491
open CycleCut1491 CycleCut1491.Word CutRootTransfer1491 BlockGraft1491 TerminalCore1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem number_eq (U : Finset V) {x y : V} (hx : x∈U) (hy : y∈U) :
    number U x hx=number U y hy ↔ x=y := by
  constructor
  · intro h; simpa only [repr] using congrArg (vertex U) h
  · rintro rfl; rfl

def basePort (G : SimpleGraph V) (U : Finset V) (f : V → V)
    (hm : ∀v,f v∈U) (hf : ∀v∈U,f v=v)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U) (t : V) (ht : t∈U) :
    OnPort (system G U f hm hf cross) (number U t ht) (fiber G f t (hf _ ht)) where
  incl := {toFun:=Subtype.val,inj':=Subtype.val_injective,map_rel_iff':=Iff.rfl}
  root_eq := (repr U t ht).symm
  covers := by
    intro v
    change (∃w : {x : V // f x=t},w.val=v) ↔ number U (f v) _=number U t _
    rw [number_eq]
    constructor
    · rintro ⟨w,rfl⟩; exact w.property
    · exact fun h => ⟨⟨v,h⟩,rfl⟩

def terminalPort (G : SimpleGraph V) (U : Finset V) (f : V → V)
    (hm : ∀v,f v∈U) (hf : ∀v∈U,f v=v)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U)
    (u : V) (hu : u∈U) (Q : Pendant G) (hQ : Covered Q f u) :
    OnPort (system G U f hm hf cross) (number U u hu) (terminalPrefix Q.gadgetOrder Q.hsize Q.bridgeLength) where
  incl := Q.embedding
  root_eq := hQ.1.trans (repr U u hu).symm
  covers := fun v => (hQ.2 v).trans (number_eq U (hm v) hu).symm

theorem port_list (G : SimpleGraph V) (U : Finset V) (f : V → V)
    (hm : ∀v,f v∈U) (hf : ∀v∈U,f v=v)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U)
    (cut : ∀u∈U,u∈cuts G ↔ ∃v,v≠u ∧ f v=u) (card : 3 ≤ (U∩cuts G).card)
    (t : V) (ht : t∈U) (P : Pendant G) (maximal : ∀Q : Pendant G,score Q ≤ score P)
    (shape : ∀u∈U,u∈cuts G → u≠t → ∃Q : Pendant G,Covered Q f u) :
    let F := system G U f hm hf cross
    let i := number U t ht
    ∃ ps : List (Branch U.card), 2 ≤ ps.length ∧ ps.length+1 ≤ U.card ∧
      (ps.map Branch.site).Nodup ∧ i∉ps.map Branch.site ∧
      (∀p∈ps,p.size.choose 2 ≤ score P) ∧
      (∀p∈ps,Nonempty (OnPort F p.site (along (first p.size p.hsize) p.len))) ∧
      (∀v,v≠F.core (F.label v) → F.label v=i ∨ F.label v∈ps.map Branch.site) := by
  classical
  let S := (U∩cuts G).erase t
  have mem (w : S) := Finset.mem_erase.mp w.property
  have um (w : S) := (Finset.mem_inter.mp (mem w).2).1
  have available (w : S) := shape w.val (um w) (Finset.mem_inter.mp (mem w).2).2 (mem w).1
  let Q (w : S) := (available w).choose
  have cov (w : S) : Covered (Q w) f w.val := (available w).choose_spec
  let branch (w : S) : Branch U.card := ⟨number U w.val (um w),(Q w).gadgetOrder,(Q w).bridgeLength,(Q w).hsize⟩
  let ps := S.attach.toList.map branch
  have len : ps.length=S.card := by simp [ps]
  have inj : Function.Injective (fun w : S => (branch w).site) := by
    intro x y hh; exact Subtype.ext ((number_eq U (um x) (um y)).1 hh)
  have indices (v : V) (hv : v∈U) : number U v hv∈ps.map Branch.site ↔ v∈S := by
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := List.mem_map.mp h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      exact ((number_eq U (um w) hv).1 he) ▸ w.property
    · intro hh
      let w : S := ⟨v,hh⟩
      exact List.mem_map.mpr ⟨branch w,List.mem_map.mpr ⟨w,by simp,rfl⟩,rfl⟩
  have htS : t∉S := Finset.notMem_erase _ _
  have small := Finset.pred_card_le_card_erase (s:=U∩cuts G) (a:=t)
  have sub : S⊆U.erase t := fun _ hv => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,(Finset.mem_inter.mp (Finset.mem_erase.mp hv).2).1⟩
  have upper := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem ht] at upper
  have hpos := Finset.card_pos.mpr ⟨t,ht⟩
  dsimp only
  refine ⟨ps,?_,?_,?_,fun h => htS ((indices t ht).1 h),?_,?_,?_⟩
  · change (U∩cuts G).card-1 ≤ S.card at small
    omega
  · omega
  · change ((S.attach.toList.map branch).map Branch.site).Nodup
    rw [List.map_map]; exact S.attach.nodup_toList.map inj
  · intro p hp; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
    exact (Nat.le_add_right _ _).trans (maximal (Q w))
  · intro p hp; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨terminalPort G U f hm hf cross w.val (um w) (Q w) (cov w)⟩
  · intro v hv
    have ne : v≠f v := fun hh => hv (hh.trans (repr U _ (hm v)).symm)
    by_cases eq : f v=t
    · exact Or.inl ((number_eq U (hm v) ht).2 eq)
    · exact Or.inr ((indices _ (hm v)).2 (Finset.mem_erase.mpr ⟨eq,Finset.mem_inter.mpr
        ⟨hm v,(cut _ (hm v)).2 ⟨v,ne,rfl⟩⟩⟩))
end CutIntrinsic1491
end


section
namespace CutIntrinsic1491
open CycleCut1491 CycleCut1491.Word CutRootTransfer1491 BlockGraft1491 TerminalCore1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem compressible_presentation (G : SimpleGraph V) (hg : G.Connected) (P : Pendant G)
    (maximal : ∀Q : Pendant G,score Q ≤ score P)
    (U : Finset V) (f : V → V) (card : 3 ≤ (U ∩ cuts G).card)
    (hB : (G.induce (U:Set V)).Connected) (hd : ∀v∈U,(G.induce (↑(U.erase v):Set V)).Connected)
    (hm : ∀v,f v∈U) (hf : ∀v∈U,f v=v) (hc : ∀u∈U,(G.induce {x | f x=u}).Connected)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U)
    (cut : ∀u∈U,u∈cuts G ↔ ∃v,v≠u ∧ f v=u)
    (arms : ∀u∈U,u∈cuts G → u≠f (P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root) →
      ∃(a l : ℕ) (ha : 2 ≤ a) (e : (terminalPrefix a ha l).graph ≃g (G.induce {x | f x=u})),
        (e (terminalPrefix a ha l).root).val=u) :
    ∃ (k : ℕ) (B : SimpleGraph (Fin k)) (u : Fin k) (ps : List (Branch k)) (A : RootedGraph),
      B.Connected ∧ (∀v : Fin k,(B.induce ({v}ᶜ:Set (Fin k))).Connected) ∧
      valid A ∧ 2 ≤ ps.length ∧ ps.length+1 ≤ k ∧ (ps.map Branch.site).Nodup ∧
      u∉ps.map Branch.site ∧
      (∀p∈ps,p.size.choose 2+1 ≤ connected_vertex_subset_count_through A.graph A.root) ∧
      Nonempty (G ≃g (cut_multiroot_core_with_terminal_paths B u ps A 0).graph) := by
  let t := f (P.embedding (terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root)
  have ht : t∈U := hm _
  have shape (u) (hu : u∈U) (hcut : u∈cuts G) (hne : u≠t) : ∃Q : Pendant G, Covered Q f u := by
    obtain ⟨a,l,ha,e,hr⟩ := arms u hu hcut hne
    exact realizes U f hf cross u hu a l ha e hr
  obtain ⟨ps,hlen,hcard,hn,hi,hdom,hports,hcov⟩ := port_list G U f hm hf cross cut card t ht P maximal shape
  let A := fiber G f t (hf _ ht)
  let F := system G U f hm hf cross
  have validA : valid A := inward_valid hg P U f card hB hd hm hf hc cross
  have bound : 1+score P ≤ connected_vertex_subset_count_through A.graph A.root :=
    heavy_core_inward_dominates G hg P U f card hB hd hm hf hc cross
  refine ⟨U.card,indexed G U,number U t ht,ps,A,indexed_conn G U hB,indexed_delete G U hd,
    validA,hlen,hcard,hn,hi,?_,?_⟩
  · intro p hp; have hh := hdom p hp; omega
  · exact recognize F (number U t ht) ps A 0 hn hi hports ⟨basePort G U f hm hf cross t ht⟩ hcov
end CutIntrinsic1491
end

theorem cut_terminal_compression_shape_from_outward_fiber_isomorphisms {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (P : CutRootTransfer1491.Pendant G)
    (maximal : ∀Q : CutRootTransfer1491.Pendant G,CutRootTransfer1491.score Q ≤ CutRootTransfer1491.score P)
    (U : Finset V) (f : V → V) (card : 3 ≤ (U ∩ CycleCut1491.cuts G).card)
    (hB : (G.induce (U:Set V)).Connected) (hd : ∀v∈U,(G.induce (↑(U.erase v):Set V)).Connected)
    (hm : ∀v,f v∈U) (hf : ∀v∈U,f v=v) (hc : ∀u∈U,(G.induce {x | f x=u}).Connected)
    (cross : ∀x y,G.Adj x y → f x≠f y → x∈U ∧ y∈U)
    (cut : ∀u∈U,u∈CycleCut1491.cuts G ↔ ∃v,v≠u ∧ f v=u)
    (arms : ∀u∈U,u∈CycleCut1491.cuts G → u≠f (P.embedding (CutRootTransfer1491.terminalPrefix P.gadgetOrder P.hsize P.bridgeLength).root) →
      ∃(a l : ℕ) (ha : 2 ≤ a) (e : (CutRootTransfer1491.terminalPrefix a ha l).graph ≃g (G.induce {x | f x=u})),
        (e (CutRootTransfer1491.terminalPrefix a ha l).root).val=u) :
    ∃ (k : ℕ) (B : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k)) (A : CycleCut1491.Word.RootedGraph),
      B.Connected ∧ (∀v : Fin k,(B.induce ({v}ᶜ:Set (Fin k))).Connected) ∧
      CycleCut1491.Word.valid A ∧ 2 ≤ ps.length ∧ ps.length+1 ≤ k ∧ (ps.map TerminalCore1491.Branch.site).Nodup ∧
      u∉ps.map TerminalCore1491.Branch.site ∧
      (∀p∈ps,p.size.choose 2+1 ≤ connected_vertex_subset_count_through A.graph A.root) ∧
      Nonempty (G ≃g (cut_multiroot_core_with_terminal_paths B u ps A 0).graph) := by exact CutIntrinsic1491.compressible_presentation G hg P maximal U f card hB hd hm hf hc cross cut arms
