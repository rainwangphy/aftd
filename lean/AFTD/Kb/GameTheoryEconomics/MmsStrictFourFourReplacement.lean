import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne

/-!
# mms_strict_four_four_replacement

Topic: fair_division   Node: d724971d2752

Provenance: helper lemma. Step toward subadditive_half_mms_five, OP-4106, IN-2979, session 3. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/session3.md.

Let five rows each have five pairwise disjoint classes. Each row wins one side of every cut of each of its classes and rejects the empty set. Suppose a region supports disjoint wins of multiplicities 5,2,2 or 3,3,1,1 on distinct rows. Either some proper subset supports simultaneous disjoint wins of multiplicities 4,4 on two distinct rows, or there is a rainbow or a 2,2,2,1 packing on four distinct rows in the full ground set.
-/

namespace MmsMinimum
open Finset MmsNext MmsGuard MmsDouble MmsRotate
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e : I} {S T G : Finset α}

def PairFour (W : I → Finset α → Prop) (S : Finset α) :=
  ∃ a b, a ≠ b ∧ P W S [a,a,a,a,b,b,b,b]

variable [Fintype α]

theorem touchAll (h : Blocked W C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : P W S [a,a,b,b]) (q : P W (univ \ S) [c,c,c,c]) (t : I) :
    ¬ Disjoint S (C d t) := by
  intro free
  have w := share (l := [c,c]) h free q
  exact h.no a b c d ab ac ad bc bd cd ((p.join w disjoint_sdiff).up (subset_univ _))

theorem shrink (h : Blocked W C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : P W G [a,a,a,a,a,b,b,c,c]) :
    ∃ H ⊆ G, PairFour W H ∧ ¬ G ⊆ H := by
  have perm : ([0,0,0,0,0,1,1,2,2] : List I).Perm [1,1,2,2,0,0,0,0,0] := by decide
  have r : P W G ([b,b,c,c,a] ++ [a,a,a,a]) := p.shuffle (perm.map ![a,b,c,d,d])
  obtain ⟨S,T,sub,off,x,y⟩ := r.pieces
  obtain ⟨L,sz,_,four⟩ := h.four bc ab.symm bd ac.symm cd ad x
  have all : P W S ([b,b,c,c] ++ [a]) := x
  obtain ⟨R,_,rs,_,w,_⟩ := all.pieces
  have inc : R ⊆ S := subset_union_left.trans rs
  have touch := touchAll h bc ab.symm bd ac.symm cd ad (w.up inc)
    (y.up (subset_sdiff.mpr ⟨subset_univ _,off.symm⟩))
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (univ : Finset I).card by rw [sz,card_univ,Fintype.card_fin]; decide)
  let H := L.biUnion (C d) ∩ S ∪ T
  have hg : H ⊆ G := (union_subset_union inter_subset_right (Subset.refl _)).trans sub
  refine ⟨H,hg,⟨d,a,ad.symm,four.join y (off.mono_left inter_subset_right)⟩,?_⟩
  intro back
  apply touch k
  have keep : S ⊆ L.biUnion (C d) := by
    intro z hz
    exact (mem_inter.mp ((mem_union.mp (back (sub (mem_union_left _ hz)))).resolve_right
      (disjoint_left.mp off hz))).1
  apply Disjoint.mono_left keep
  exact (disjoint_biUnion_left _ _ _).mpr fun i hi => (h.cut d).1 fun eq => hk (eq ▸ hi)

theorem lift3311 (h : Blocked W C) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,d]) : P W G [e,e,e,e,e,a,a,b,b] := by
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have perm : ([0,0,0,1,1,1,2,3] : List I).Perm [0,1,2,3,0,0,1,1] := by decide
  have r : P W G ([a,b,c,d] ++ [a,a,b,b]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨X,Y,sub,off,x,y⟩ := r.pieces
  have w (i) : W e (C e i ∩ X) := by
    rcases (h.cut e).2 i X with win|win
    · exact win
    exact (h.miss (((x.join (one win) disjoint_sdiff).shuffle
      (pairwiseOrder ab ac ad ae bc bd be cd ce de)).up (subset_univ _))).elim
  have fresh : P W X (List.replicate 5 e) := reps.mpr
    ⟨fun i => C e i ∩ X,w,fun _ => inter_subset_right,
      fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left ((h.cut e).1 g)⟩
  exact (fresh.join y off).up sub

end
end MmsMinimum

open Finset MmsNext MmsGuard MmsRotate MmsMinimum

theorem mms_strict_four_four_replacement {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (G : Finset α) (a b c d e : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (ae : a ≠ e) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e)
    (de : d ≠ e)
    (p : ∃ l ∈ ([[a,a,a,a,a,b,b,c,c],[a,a,a,b,b,b,c,d]] : List (List (Fin 5))),
      mms_pack_slots W ∅ G (l.map fun x => (x,false))) :
    (∃ H ⊆ G, (∃ i j : Fin 5, i ≠ j ∧
      mms_pack_slots W ∅ H ([i,i,i,i,j,j,j,j].map fun x => (x,false))) ∧ ¬ G ⊆ H) ∨
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  by_contra no
  have h : Blocked W C :=
    ⟨cut,ne,fun w => no (.inr (.inl w)),fun i j k l ij ik il jk jl kl w =>
      no (.inr (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩))⟩
  apply no
  left
  obtain ⟨l,hl,w⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl
  · exact MmsMinimum.shrink h ab ac ad bc bd cd w
  exact MmsMinimum.shrink h ae.symm be.symm ce.symm ab ac bc
    (MmsMinimum.lift3311 (a := a) (b := b) (c := c) (d := d) (e := e) h
      ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ w)
