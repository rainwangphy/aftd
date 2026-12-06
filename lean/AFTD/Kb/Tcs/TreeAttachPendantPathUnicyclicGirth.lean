import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkCycleMeanHitQuadratic
import AFTD.Kb.Tcs.SimpleWalkPendantResistancePotentialExtension
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsUnicyclic

/-!
# tree_attach_pendant_path_unicyclic_girth

Topic: graphs   Node: bd276e583635

Provenance: helper lemma. step towards unicyclic_hitting_index_maximized_by_cycle_with_one_tail

Attaching a pendant path of any length to a finite unicyclic graph yields a unicyclic graph with the same girth.
-/

open SimpleGraph Finset
namespace PendantCycle

def level {V : Type*} {q : ℕ} : Fin q ⊕ V → ℕ := Sum.elim (fun i => i.val+1) (fun _ => 0)

theorem one_lower {V : Type*} {q : ℕ} (G : SimpleGraph V) (r : V) (i : Fin q) (x y : Fin q ⊕ V)
    (hx : (tree_attach_pendant_path q G r).Adj (.inl i) x)
    (hy : (tree_attach_pendant_path q G r).Adj (.inl i) y)
    (hxd : level x ≤ i.val+1) (hyd : level y ≤ i.val+1) : x=y := by
  rcases x with j|v <;> rcases y with k|w <;>
    simp only [tree_attach_pendant_path,level,Sum.elim_inl,Sum.elim_inr] at hx hy hxd hyd
  · congr 1;apply Fin.ext;omega
  · omega
  · omega
  · simp [hx.2,hy.2]

def coreCopy {V : Type*} (q : ℕ) (G : SimpleGraph V) (r : V) : Copy G (tree_attach_pendant_path q G r) :=
  ⟨⟨Sum.inr,fun h => h⟩,Sum.inr_injective⟩

theorem contained {V : Type*} (q : ℕ) (G : SimpleGraph V) (r : V) (k : ℕ) :
    cycleGraph (k+3) ⊑ tree_attach_pendant_path q G r ↔ cycleGraph (k+3) ⊑ G := by
  classical
  refine ⟨?_,fun h => h.trans ⟨coreCopy q G r⟩⟩
  rintro ⟨f⟩
  obtain ⟨x,_,hm⟩ := exists_max_image (univ : Finset (Fin (k+3))) (fun v => level (f v)) univ_nonempty
  have no (i : Fin q) (h : f x=.inl i) : False := by
    have crd : 1 < ((cycleGraph (k+3)).neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree,CycleHit.degree_any];decide
    obtain ⟨j,hj,l,hl,hjl⟩ := one_lt_card.mp crd
    have h₁ := f.toHom.map_rel' (((cycleGraph _).mem_neighborFinset x j).mp hj)
    have h₂ := f.toHom.map_rel' (((cycleGraph _).mem_neighborFinset x l).mp hl)
    change (tree_attach_pendant_path q G r).Adj (f x) (f j) at h₁
    change (tree_attach_pendant_path q G r).Adj (f x) (f l) at h₂
    rw [h] at h₁ h₂
    have hfj := hm j (mem_univ _)
    have hfl := hm l (mem_univ _)
    rw [h] at hfj hfl
    exact hjl (f.injective (one_lower G r i (f j) (f l) h₁ h₂ hfj hfl))
  have hz : level (f x)=0 := by
    cases h : f x with
    | inl i => exact (no i h).elim
    | inr v => rfl
  have hcore (y) : ∃ v : V, f y=.inr v := by
    have h := hm y (mem_univ _);rw [hz] at h
    cases hy : f y with
    | inl i => rw [hy] at h;change i.val+1≤0 at h;omega
    | inr v => exact ⟨v,rfl⟩
  choose t ht using hcore
  refine ⟨⟨⟨t,?_⟩,?_⟩⟩
  · intro a b h
    have e := f.toHom.map_rel' h
    change (tree_attach_pendant_path q G r).Adj (f a) (f b) at e
    rw [ht,ht] at e;exact e
  · intro a b h;change t a=t b at h;apply f.injective;change f a=f b;rw [ht,ht,h]

theorem girth {V : Type*} (q : ℕ) (G : SimpleGraph V) (r : V) :
    (tree_attach_pendant_path q G r).girth=G.girth := by
  classical
  let H := tree_attach_pendant_path q G r
  have cycles (n : ℕ) (hn : 3≤n) : cycleGraph n ⊑ H ↔ cycleGraph n ⊑ G := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
    have he : n=k+3 := by omega
    rw [he];exact contained q G r k
  have convertCycle (hJ : ¬H.IsAcyclic) : G.girth≤H.girth ∧ ¬G.IsAcyclic := by
    obtain ⟨v,p,hp,he⟩ := exists_girth_eq_length.mpr hJ
    have hn := three_le_girth hJ
    have copyH := (cycleGraph_isContained_iff (show 2<H.girth by omega)).2 ⟨v,p,hp,he.symm⟩
    obtain ⟨w,z,hz,hℓ⟩ := (cycleGraph_isContained_iff (show 2<H.girth by omega)).1 ((cycles _ hn).1 copyH)
    exact ⟨(girth_le_length hz).trans_eq hℓ,fun ac => ac z hz⟩
  by_cases hH : H.IsAcyclic
  · have hG : G.IsAcyclic := by
      intro v p hp
      exact hH (p.map (coreCopy q G r).toHom) (hp.map (coreCopy q G r).injective)
    exact hH.girth_eq_zero.trans hG.girth_eq_zero.symm
  · have hh := convertCycle hH
    exact le_antisymm ((show G ⊑ H from ⟨coreCopy q G r⟩).girth_le hh.2) hh.1

end PendantCycle

/-- Attaching a pendant path preserves unicyclicity and girth; this keeps the merged graph inside the girth-g class for the induction. -/
theorem tree_attach_pendant_path_unicyclic_girth {V : Type*} [Fintype V]
    (q : ℕ) (G : SimpleGraph V) (hG : is_unicyclic G) (r : V) :
    is_unicyclic (tree_attach_pendant_path q G r) ∧
    (tree_attach_pendant_path q G r).girth = G.girth := by
  classical
  refine ⟨⟨(tree_attach_pendant_path_geometry q G hG.1 r).1,?_⟩,PendantCycle.girth q G r⟩
  have he : Nat.card G.edgeSet=Fintype.card V := by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card];exact hG.2
  rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  by_cases hq : q=0
  · subst q;rw [Nat.zero_add,←Nat.card_congr (CycleArmKernel.zeroIso G r).mapEdgeSet,he]
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,tree_attach_pendant_path_edge_count_positive _ G r (by omega)]
    have he' : G.edgeFinset.card=Fintype.card V := by rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,he]
    omega
