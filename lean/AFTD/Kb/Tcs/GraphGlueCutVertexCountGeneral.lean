import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.GraphGlueConnectedSetCrossesRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff

/-!
# graph_glue_cut_vertex_count_general

Topic: graphs   Node: 2f7f41db1677

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

Gluing nontrivial connected graphs adds one common cut vertex and retains exactly the cuts away from each identified vertex.
-/

section
namespace CoreCut1491
open CycleCut1491
theorem left_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W) (hy : y≠x) (hK : K.Connected) :
    Sum.inl y∈cuts (graph_glue_at_root H K x r) ↔ y∈cuts H := by
  have hx : Sum.inl x ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp [Ne.symm hy]
  have h := graph_glue_rooted_set_connected_iff H K x r _ hx
  have hl : {v : V | Sum.inl v ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r}))}={y}ᶜ := by ext; simp
  have hr : {v : W | graph_glue_right_vertex x r v ∈ ({Sum.inl y}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by
    ext v; by_cases hh : v=r <;> simp [hh,graph_glue_right_vertex,Ne.symm hy]
  rw [hl,hr,full_iff] at h
  simpa [mem_cuts,hK] using not_congr h

theorem right_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (v : {w : W // w≠r}) (hH : H.Connected) :
    Sum.inr v∈cuts (graph_glue_at_root H K x r) ↔ v.val∈cuts K := by
  have hx : Sum.inl x ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r})) := by simp
  have h := graph_glue_rooted_set_connected_iff H K x r _ hx
  have hl : {u : V | Sum.inl u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}=Set.univ := by ext; simp
  have hr : {u : W | graph_glue_right_vertex x r u ∈ ({Sum.inr v}ᶜ : Set (V ⊕ {z : W // z≠r}))}={v.val}ᶜ := by
    ext u
    by_cases hh : u=r
    · subst u; simp [graph_glue_right_vertex,Ne.symm v.property]
    · simp [graph_glue_right_vertex,hh,Subtype.ext_iff]
  rw [hl,hr,full_iff] at h
  simpa [mem_cuts,hH] using not_congr h

theorem glue_new_cut {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hu : ∃u:V,u≠x) (hv : ∃v:W,v≠r) :
    Sum.inl x∈cuts (graph_glue_at_root H K x r) := by
  rw [mem_cuts]
  intro hc
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have hh := graph_glue_connected_set_crosses_root H K x r _ hc u ⟨v,hv⟩ (by simpa using hu) (by simp)
  simpa using hh

theorem glue_cut_formula {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hu : ∃u:V,u≠x) (hv : ∃v:W,v≠r) :
    cut_vertex_count (graph_glue_at_root H K x r) =
      ((cuts H).erase x).card+((cuts K).erase r).card+1 := by
  classical
  let A := insert x ((cuts H).erase x)
  let B := Finset.univ.filter (fun v : {w : W // w≠r} => v.val∈cuts K)
  have he : cuts (graph_glue_at_root H K x r) = (A.map Function.Embedding.inl) ∪ (B.map Function.Embedding.inr) := by
    ext z
    cases z with
    | inl y =>
      have hh : (Sum.inl y : V ⊕ {w:W // w≠r}) ∉ B.map Function.Embedding.inr := by
        intro hh; obtain ⟨v,_,he⟩ := Finset.mem_map.mp hh; cases he
      rw [Finset.mem_union,show (Sum.inl y : V ⊕ {w:W // w≠r})∈A.map Function.Embedding.inl ↔ y∈A from Finset.mem_map' _]
      by_cases hy : y=x
      · subst y
        exact iff_of_true (glue_new_cut _ _ _ _ hu hv) (Or.inl (Finset.mem_insert_self _ _))
      · simpa [A,hh,hy] using left_cut H K x y r hy hK
    | inr v =>
      have hh : (Sum.inr v : V ⊕ {w:W // w≠r}) ∉ A.map Function.Embedding.inl := by
        intro hh; obtain ⟨u,_,he⟩ := Finset.mem_map.mp hh; cases he
      rw [Finset.mem_union,show (Sum.inr v : V ⊕ {w:W // w≠r})∈B.map Function.Embedding.inr ↔ v∈B from Finset.mem_map' _]
      simpa [B,hh] using right_cut H K x r v hH
  have hd : Disjoint (A.map (Function.Embedding.inl : V ↪ V ⊕ {w : W // w≠r})) (B.map Function.Embedding.inr) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v,_,he⟩ := Finset.mem_map.mp hz'
    cases he
  have hB : B.card=((cuts K).erase r).card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv; exact Finset.mem_erase.mpr ⟨v.property,(Finset.mem_filter.mp hv).2⟩
    · intro x hx y hy; exact Subtype.ext
    · intro v hv
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hv
      exact ⟨⟨v,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩
  change (cuts _).card=_
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,hB]
  dsimp only [A]
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  omega
end CoreCut1491
end

theorem graph_glue_cut_vertex_count_general {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hu : ∃u:V,u≠x) (hv : ∃v:W,v≠r) :
    cut_vertex_count (graph_glue_at_root H K x r) =
      ((CycleCut1491.cuts H).erase x).card+((CycleCut1491.cuts K).erase r).card+1 := by exact CoreCut1491.glue_cut_formula H K x r hH hK hu hv
