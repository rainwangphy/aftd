import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# two_connected_graph_has_bipolar_prefix_suffix_order

Topic: graphs   Node: 1feb24d211b4

Provenance: helper lemma. Multiroot block estimate for arXiv:2612.00029, Conjectures 1 and 51, sections 8.3 and 8.4. The classical st-numbering theorem is proved here from vertex-deletion connectivity.

A finite graph remaining connected after every vertex deletion admits a vertex order between any prescribed distinct first and last vertices such that every nontrivial prefix and suffix induces a connected graph.
-/

section
namespace BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Conn (G : SimpleGraph V) (U : Finset V) := (G.induce (U:Set V)).Connected

theorem single (G : SimpleGraph V) (v : V) : Conn G {v} := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨v,Finset.mem_singleton_self _⟩,fun u => ?_⟩
  have he : u=⟨v,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp u.property)
  rw [he]

theorem insert_adj (G : SimpleGraph V) (U : Finset V) {u v : V}
    (hc : Conn G U) (hu : u∈U) (ha : G.Adj u v) : Conn G (insert v U) := by
  let T := insert v U
  have hs : (U:Set V) ⊆ (T:Set V) := fun _ h => Finset.mem_insert_of_mem h
  let f := G.induceHomOfLE hs
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨u,hs hu⟩,fun t => ?_⟩
  rcases Finset.mem_insert.mp t.property with h|h
  · apply SimpleGraph.Adj.reachable
    change G.Adj u t.val
    rwa [h]
  · exact (hc (⟨u,hu⟩ : (U:Set V)) ⟨t.val,h⟩).map f.toHom

theorem boundary (G : SimpleGraph V) (U : Finset V) (hU : Conn G U) (P : V → Prop)
    {u v : V} (hu : u∈U) (hv : v∈U) (h1 : P u) (h2 : ¬P v) :
    ∃ a∈U, ∃ b∈U, P a ∧ ¬P b ∧ G.Adj a b := by
  obtain ⟨w⟩ := hU (⟨u,hu⟩ : (U:Set V)) ⟨v,hv⟩
  obtain ⟨d,_,ha,hb⟩ := w.exists_boundary_dart {z | P z.val} h1 h2
  exact ⟨d.fst.val,d.fst.property,d.snd.val,d.snd.property,ha,hb,d.adj⟩

theorem greedy (G : SimpleGraph V) (hdel : ∀v:V,Conn G ({v}ᶜ : Finset V))
    (U : Finset V) (hU : Conn G U) {s t w : V} (hs : s∉U) (ht : t∈U) (hw : w∈U) (hwt : w≠t) :
    ∃z∈U, z≠t ∧ (∃a∉U,G.Adj a z) ∧ Conn G (U.erase z) := by
  classical
  let B := fun z : V => z∈U ∧ ∃a∉U,G.Adj a z
  have initial : ∃z, B z ∧ z≠t := by
    obtain ⟨a,_,z,hz,ha,hu,hadj⟩ := boundary G ({t}ᶜ) (hdel t) (fun v => v∉U)
      (u:=s) (v:=w) (by simp; exact fun e => hs (e ▸ ht)) (by simpa using hwt) hs (by simpa using hw)
    exact ⟨z,⟨not_not.mp hu,⟨a,ha,hadj⟩⟩,by simpa using hz⟩
  let F := U.powerset.filter (fun D => t∈D ∧ Conn G D ∧ ∃z,B z ∧ z∉D)
  obtain ⟨z,hz,hzt⟩ := initial
  have seed : {t}∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ht),
    Finset.mem_singleton_self _,single _ _,z,hz,by simpa using hzt⟩
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image F Finset.card ⟨_,seed⟩
  obtain ⟨hdsub,htD,hDc,z',hz'B,hz'D⟩ := Finset.mem_filter.mp hD
  have hDsub := Finset.mem_powerset.mp hdsub
  have extend (a b : V) (ha : a∈D) (hb : b∈U) (hab : G.Adj a b) (hbD : b∉D) :
      ∀c,B c → c∉D → c=b := by
    intro c hc hcD
    by_contra hcb
    have hin : insert b D∈F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hDsub),
      Finset.mem_insert_of_mem htD,insert_adj _ _ hDc ha hab,c,hc,by simp [hcb,hcD]⟩
    have h := hmax _ hin
    rw [Finset.card_insert_of_notMem hbD] at h
    omega
  have frontier (a b : V) (ha : a∈D) (hb : b∈U) (hab : G.Adj a b) (hbD : b∉D) : b=z' :=
    (extend a b ha hb hab hbD z' hz'B hz'D).symm
  obtain ⟨a,_,b,hb,ha,hbD,hab⟩ := boundary G U hU (fun v => v∈D) ht hz'B.1 htD hz'D
  have hbz := frontier a b ha hb hab hbD
  subst b
  have hz't : z'≠t := fun he => hz'D (he ▸ htD)
  have heq : U.erase z'=D := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxz,hxU⟩ := Finset.mem_erase.mp hx
      by_contra hxD
      let P := fun y : V => y∈U ∧ y∉D
      have hs' : s≠z' := fun he => hs (he ▸ hz'B.1)
      obtain ⟨u,hu,v,hv,huP,hvP,huv⟩ := boundary G ({z'}ᶜ) (hdel z') P
        (u:=x) (v:=s) (by simpa using hxz) (by simpa using hs') ⟨hxU,hxD⟩ (fun h => hs h.1)
      have huz : u≠z' := by simpa using hu
      by_cases hvU : v∈U
      · have hvD : v∈D := by by_contra h; exact hvP ⟨hvU,h⟩
        exact huz (frontier v u hvD huP.1 huv.symm huP.2)
      · exact huz (extend a z' ha hz'B.1 hab hz'D u ⟨huP.1,v,hvU,huv.symm⟩ huP.2)
    · intro hx
      exact Finset.mem_erase.mpr ⟨fun h => hz'D (h ▸ hx),hDsub hx⟩
  exact ⟨z',hz'B.1,hz't,hz'B.2,heq ▸ hDc⟩
end BipolarCut1491
end

section
namespace BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]

def Good (G : SimpleGraph V) (s t : V) (l : List V) : Prop :=
  l.Nodup ∧ l.head?=some s ∧ t∉l ∧
  ∀ i, 0 < i → i ≤ l.length → Conn G (l.take i).toFinset ∧ Conn G (l.take i).toFinsetᶜ

theorem complete_list (G : SimpleGraph V) (hdel : ∀v:V,Conn G ({v}ᶜ : Finset V))
    (s t : V) (l : List V) (h : Good G s t l) :
    ∃d : List V, Good G s t d ∧ d.toFinsetᶜ={t} := by
  classical
  generalize hk : l.toFinsetᶜ.card=k
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    obtain ⟨hn,hs,ht,hc⟩ := h
    let U := l.toFinsetᶜ
    have hsn : s∈l := List.mem_of_mem_head? (by rw [hs]; rfl)
    have hsp : 0 < l.length := List.length_pos_iff.mpr (fun he => by simp [he] at hsn)
    have hc' := hc l.length hsp le_rfl
    rw [List.take_length] at hc'
    have hmt : t∈U := by simpa [U] using ht
    by_cases hlast : ∀v∈U,v=t
    · refine ⟨l,⟨hn,hs,ht,hc⟩,?_⟩
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmt,hlast⟩
    · push_neg at hlast
      obtain ⟨w,hw,hwt⟩ := hlast
      obtain ⟨z,hz,hzt,⟨a,ha,haZ⟩,herase⟩ := greedy G hdel U hc'.2
        (s:=s) (by simpa [U] using hsn) hmt hw hwt
      let d := l++[z]
      have hz' : z∉l := by simpa [U] using hz
      have hset : d.toFinset=insert z l.toFinset := by ext; simp [d,or_comm]
      have hcompl : d.toFinsetᶜ=U.erase z := by ext; simp [hset,U,and_comm]
      have hcD : Conn G d.toFinset := by
        rw [hset]
        exact insert_adj _ _ hc'.1 (by simpa [U] using ha) haZ
      have hgood : Good G s t d := by
        refine ⟨by simpa [d,List.nodup_append',List.disjoint_singleton] using And.intro hn hz',by
          cases l with
          | nil => simp at hsn
          | cons b bs => simpa [d] using hs,by simp [d,ht,Ne.symm hzt],?_⟩
        intro i hi hi'
        by_cases hold : i ≤ l.length
        · have he : d.take i=l.take i := List.take_append_of_le_length hold
          rw [he]
          exact hc _ hi hold
        · have he : i=d.length := by simp [d] at hi' ⊢; omega
          rw [he,List.take_length,hcompl]
          exact ⟨hcD,herase⟩
      have hlt : d.toFinsetᶜ.card < k := by rw [hcompl,←hk]; exact Finset.card_erase_lt_of_mem hz
      exact ih _ hlt d hgood rfl

structure Layout (G : SimpleGraph V) (s t : V) (n : ℕ) where
  rank : V → ℕ
  bound : ∀v,rank v < n
  surj : ∀ j, j < n → ∃v,rank v=j
  zero : rank s=0
  last : rank t=n-1
  sides : ∀ j, 0 < j → j < n →
    Conn G (Finset.univ.filter (fun v => rank v < j)) ∧
    Conn G (Finset.univ.filter (fun v => j ≤ rank v))

theorem layout_exists (G : SimpleGraph V) (hdel : ∀v:V,Conn G ({v}ᶜ : Finset V))
    (s t : V) (hst : s≠t) : Nonempty (Layout G s t (Fintype.card V)) := by
  classical
  have seed : Good G s t [s] := by
    refine ⟨by simp,by simp,by simp [Ne.symm hst],?_⟩
    intro i hi hi'
    have he : i=1 := by simp at hi'; omega
    simpa [he] using And.intro (single G s) (hdel s)
  obtain ⟨L,⟨hnd,hhead,ht,hsides⟩,he⟩ := complete_list G hdel s t [s] seed
  let d := L++[t]
  have hn : d.Nodup := by simpa [d,List.nodup_append',List.disjoint_singleton] using And.intro hnd ht
  have hall (v : V) : v∈d := by
    by_cases hv : v∈L
    · simp [d,hv]
    · have h : v∈L.toFinsetᶜ := by simpa using hv
      rw [he,Finset.mem_singleton] at h
      simp [d,h]
  have hu : d.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hall v))
  have hd : d.length=Fintype.card V := by rw [←List.toFinset_card_of_nodup hn,hu,Finset.card_univ]
  let f := fun v : V => d.idxOf v
  have hs : f s=0 := by
    cases L with
    | nil => simp at hhead
    | cons x xs =>
      have hx : x=s := by simpa using hhead
      simp [f,d,hx]
  have hlast : f t=Fintype.card V-1 := by
    simp [f,d,List.idxOf_append,ht,←hd]
  refine ⟨⟨f,(fun v => by rw [←hd]; exact List.idxOf_lt_length_iff.mpr (hall v)),?_,hs,hlast,?_⟩⟩
  · intro j hj
    have hj' : j < d.length := by omega
    exact ⟨d[j], hn.idxOf_getElem j hj'⟩
  · intro j hj hj'
    have hjL : j ≤ L.length := by have h := hd; simp [d] at h; omega
    obtain ⟨h1,h2⟩ := hsides j hj hjL
    have hset : Finset.univ.filter (fun v => f v < j)=(L.take j).toFinset := by
      ext v
      have eq : d.take j=L.take j := List.take_append_of_le_length hjL
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,←eq] using
        (List.mem_take_iff_idxOf_lt (n:=j) (hall v)).symm
    have hset' : Finset.univ.filter (fun v => j ≤ f v)=(L.take j).toFinsetᶜ := by
      rw [←hset]; ext; simp
    rw [hset,hset']
    exact ⟨h1,h2⟩
end BipolarCut1491
end

theorem two_connected_graph_has_bipolar_prefix_suffix_order {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hdel : ∀v:V,BipolarCut1491.Conn G ({v}ᶜ : Finset V))
    (s t : V) (hst : s≠t) : Nonempty (BipolarCut1491.Layout G s t (Fintype.card V)) := by exact BipolarCut1491.layout_exists G hdel s t hst
