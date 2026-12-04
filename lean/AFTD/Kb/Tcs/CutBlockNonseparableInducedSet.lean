import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSplitPreservingConnectedMarkedSet
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.G

/-!
# cut_block_nonseparable_induced_set

Topic: graphs   Node: 65c53fe4a97f

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

An induced set of at least two vertices that is connected and remains connected upon deleting any one of its vertices.
-/

section
namespace CutSeparator1491
open CycleCut1491 CycleCut1491.Word
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def Nonseparable (G : SimpleGraph V) (U : Finset V) : Prop :=
  2 ≤ U.card ∧ (G.induce (U:Set V)).Connected ∧ ∀ x∈U, (G.induce (↑(U.erase x):Set V)).Connected

structure Fibers (G : SimpleGraph V) where
  core : Finset V
  block : Nonseparable G core
  root : V → V
  root_mem : ∀ x, root x∈core
  fixes : ∀ x∈core, root x=x
  cross : ∀ x y, G.Adj x y → root x≠root y → x∈core ∧ y∈core

def valEmb (S : Finset V) : R S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

def lift (S U : Finset V) : Finset (R S) := Finset.univ.filter (fun x : R S => x.val∈U)

theorem mem_lift (S U : Finset V) (x : R S) : x∈lift S U ↔ x.val∈U := by simp [lift]

theorem restore (S U : Finset V) (hd : Disjoint S U) : (lift S U).map (valEmb S)=U := by
  ext v
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    exact (mem_lift _ _ _).1 hx
  · intro h
    let x : R S := ⟨v,fun hv => Finset.disjoint_left.mp hd hv h⟩
    exact Finset.mem_map.mpr ⟨x,(mem_lift _ _ _).2 h,rfl⟩

theorem push_connected (G : SimpleGraph V) (S : Finset V) (T : Finset (R S)) :
    ((G.induce {x | x∉S}).induce (T:Set (R S))).Connected ↔
      (G.induce (↑(T.map (valEmb S)):Set V)).Connected := by
  let f (t : (T:Set (R S))) : (↑(T.map (valEmb S)):Set V) :=
    ⟨t.val.val,Finset.mem_map.mpr ⟨t.val,t.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have eq := congrArg (fun z : (↑(T.map (valEmb S)):Set V) => z.val) h
      exact Subtype.ext (Subtype.ext eq)
    · intro t
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp t.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let iso : ((G.induce {x | x∉S}).induce (T:Set (R S))) ≃g
      (G.induce (↑(T.map (valEmb S)):Set V)) :=
    {toEquiv := Equiv.ofBijective f bij, map_rel_iff' := by intro _ _; rfl}
  exact iso.connected_iff

theorem push_block (G : SimpleGraph V) (S : Finset V) (T : Finset (R S)) :
    Nonseparable (G.induce {x | x∉S}) T ↔ Nonseparable G (T.map (valEmb S)) := by
  have eq (t : R S) : (T.erase t).map (valEmb S)=(T.map (valEmb S)).erase t.val := by
    exact Finset.map_erase _ _ _
  constructor
  · rintro ⟨hcard,hc,hd⟩
    refine ⟨by simpa only [Finset.card_map] using hcard,(push_connected _ _ _).mp hc,?_⟩
    intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hv
    change (G.induce (↑((T.map (valEmb S)).erase t.val):Set V)).Connected
    rw [←eq t]
    exact (push_connected _ _ _).mp (hd t ht)
  · rintro ⟨hcard,hc,hd⟩
    refine ⟨by simpa only [Finset.card_map] using hcard,(push_connected _ _ _).mpr hc,?_⟩
    intro t ht
    apply (push_connected _ _ _).mpr
    rw [eq]
    exact hd _ (Finset.mem_map.mpr ⟨t,ht,rfl⟩)

theorem identity_fibers (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hd : ∀ r:V, (G.induce ({r}ᶜ:Set V)).Connected) : ∃ D : Fibers G, D.core=Finset.univ := by
  classical
  have block : Nonseparable G Finset.univ := by
    refine ⟨by simpa using hn,?_,?_⟩
    · rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hg
    · intro x _
      have e : (↑(Finset.univ.erase x):Set V)=({x}ᶜ:Set V) := by ext; simp
      rw [e]; exact hd x
  exact ⟨⟨Finset.univ,block,id,by simp,by simp,by simp⟩,rfl⟩
end CutSeparator1491
end

def cut_block_nonseparable_induced_set {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V) : Prop := CutSeparator1491.Nonseparable G B
