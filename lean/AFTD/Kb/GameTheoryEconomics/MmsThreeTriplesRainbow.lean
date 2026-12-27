import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange

/-!
# mms_three_triples_rainbow

Topic: fair_division   Node: 1df340bf5cb0

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Strengthen the condition in subadditive_half_mms_pair_orientation for five agents. See state/campaigns/subadditive_half_mms_five/cube.md and experiment 83101.

On a finite set there are five rows with five internally disjoint classes each, each class equipped with a monotone self-dual rule. Wins may be arbitrary except that each subset of a class accepted by its rule must win for the row. Suppose in a pool G three distinct rows have three wins each, all nine disjoint. Then on the full set there are disjoint wins for all five rows.
-/

namespace MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable [Fintype α]

theorem trim (h : Counter W C R) (p : Prize W G) : ∃ S ⊆ G, Prize W S ∧ ¬ G ⊆ S := by
  obtain ⟨a,b,c,d,e,n,p⟩ := p
  have perm : ([0,0,0,0,1,1,1,1,2,3] : List I).Perm [0,1,2,3,0,0,0,1,1,1] := by decide
  have s : P W G ([a,b,c,d] ++ [a,a,a,b,b,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,off,t,u⟩ := s.pieces
  have w : P W T ([a,b,c] ++ [d]) := t
  obtain ⟨X,Y,xy,sep,x,y⟩ := w.pieces
  obtain ⟨D,ds,wd,_,_⟩ := (show mms_pack_slots W ∅ Y [(d,false)] from y)
  have r (i) : R e i T :=
    h.cover n x wd (sep.mono_right ds) (subset_union_left.trans xy)
      (fun z hz _ => xy (mem_union_right _ (ds hz)))
  have fresh : P W (T \ C e 4) (List.replicate 3 e) := by
    apply reps.mpr
    apply pick (fun i => C e i ∩ T) (show 3 ≤ (univ.erase (4 : I)).card by simp [I])
      (fun _ _ diff => Disjoint.mono inter_subset_left inter_subset_left (h.hd e diff))
      (fun i _ => h.loc (r i))
    exact fun i hi => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left (h.hd e (mem_erase.mp hi).1)⟩
  have q : P W ((T \ C e 4) ∪ U) [e,e,e,a,a,a,b,b,b] :=
    fresh.join u (off.mono_left sdiff_subset)
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles e a b c d := ⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩
  refine ⟨_,(union_subset_union sdiff_subset (Subset.refl _)).trans sub,exchange h n' q,?_⟩
  intro back
  have win := (h.rule e 4).2 T |>.mp (r 4)
  apply win
  apply (h.rule e 4).1 (C e 4 ∩ T) _ _ ((mms_self_dual_local (h.rule e 4) T).mpr (r 4))
  intro z hz
  obtain ⟨hc,ht⟩ := mem_inter.mp hz
  have gg := (mem_union.mp (back (sub (mem_union_left _ ht)))).resolve_right
    (disjoint_left.mp off ht)
  exact ((mem_sdiff.mp gg).2 hc).elim

theorem impossible (h : Counter W C R) (p : Prize W G) : False := by
  obtain ⟨X,good,mn⟩ := exists_min_image ((univ : Finset (Finset α)).filter (Prize W)) Finset.card
    ⟨G,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  obtain ⟨S,sub,s,no⟩ := trim h (mem_filter.mp good).2
  exact no (eq_of_subset_of_card_le sub (mn S (mem_filter.mpr ⟨mem_univ _,s⟩))).symm.subset

end
end MmsCube

open Finset MmsNext MmsGuard MmsCube

theorem mms_three_triples_rainbow {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,b,c,c,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) := by
  by_contra no
  have h : Counter W C R := ⟨hd,hr,ok,no⟩
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact MmsCube.impossible h (exchange h n p)
