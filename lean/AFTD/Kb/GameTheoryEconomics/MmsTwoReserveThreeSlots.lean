import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsProtectedFourTwoNoFourFour
import AFTD.Kb.GameTheoryEconomics.MmsTwoClassOfferNoFourFour

/-!
# mms_two_reserve_three_slots

Topic: fair_division   Node: ce601f91c037

Provenance: helper lemma. Step toward subadditive_half_mms_five, OP-4106, IN-2979, session 3. Compare arXiv:2612.31277 §4 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms_five/session3.md.

Let each of five rows partition a finite set into five classes and reject the empty set. Assume wins are confined to classes, wins of the same class intersect, and every cut of a class has a winning side. Assume there are no simultaneous four wins each for two different rows. Suppose four disjoint wins of row A avoid two full classes U,V of a different row E. Then any specified two of the three remaining rows have disjoint wins on U together with any three of the four wins, or the full instance admits disjoint wins for all five rows or of multiplicities 2,2,2,1 on four different rows.
-/

namespace MmsThreeSide
open Finset MmsNext MmsGuard MmsDouble MmsRotate MmsShield MmsGuardedMix
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {a b c d e u v : I} {S T X Y Z B : Finset α}

theorem reserveHit (h : Rigid W C) (n : Roles a b c d e)
    (p : P W (Y \ C e u) [a,a]) (uy : C e u ⊆ Y) (wx : W a X)
    (xy : Disjoint X Y) (xv : Disjoint X (C e v)) (yv : Disjoint Y (C e v))
    (no : ¬ P W (Y ∪ X) [b,c]) (k : I) :
    ∃ R ⊆ C e v ∪ X, W b R ∧ Disjoint R (C c k) := by
  obtain ⟨B,bs,wb,_⟩ := supply h n uy p 0
  have block : ¬ ∃ R ⊆ X ∪ B, W c R := by
    rintro ⟨R,r,wr⟩
    obtain ⟨i,bi⟩ := h.loc _ _ wb
    obtain ⟨D,ds,wd,di⟩ := supply h n uy p i
    have sep : Disjoint D R := Disjoint.mono_right r
      (disjoint_union_right.mpr ⟨xy.symm.mono_left ds,di.mono_right bi⟩)
    exact no (((one wd).join (one wr) sep).up (union_subset (ds.trans subset_union_left)
      (r.trans (union_subset subset_union_right (bs.trans subset_union_left)))))
  exact pull h n.2.2.2.2.1 wb (stock h n wx wb (xy.mono_right bs)
    (disjoint_union_left.mpr ⟨xv,yv.mono_left bs⟩) block) k

theorem branches (h : Rigid W C) (n : Roles a b c d e)
    (p : P W (Y \ C e u) [a,a]) (uy : C e u ⊆ Y) (wx : W a X)
    (xy : Disjoint X Y) (xv : Disjoint X (C e v)) (yv : Disjoint Y (C e v)) :
    P W (Y ∪ X) [b,c] ∨ P W (C e v ∪ X) [b,c] := by
  by_cases yes : P W (Y ∪ X) [b,c]
  · exact .inl yes
  have no : ¬ P W (Y ∪ X) [c,b] := fun r => yes (r.shuffle (List.Perm.swap _ _ []))
  obtain ⟨L,l,wl,_⟩ := reserveHit h (swapped n) p uy wx xy xv yv no 0
  obtain ⟨k,lk⟩ := h.loc _ _ wl
  obtain ⟨R,r,wr,rl⟩ := reserveHit h n p uy wx xy xv yv yes k
  exact .inr (((one wr).join (one wl) (rl.mono_right lk)).up (union_subset r l))

theorem pair (h : Rigid W C) (n : Roles a b c d e) (uv : u ≠ v)
    (p : P W S [a,a,a]) (q : W a T) (off : Disjoint S T)
    (safe : Disjoint (S ∪ T) (C e u ∪ C e v)) : P W (C e u ∪ S) [b,c] := by
  have all : P W S ([a,a] ++ List.replicate 1 a) := p
  obtain ⟨Y,R,sub,sep,y,r⟩ := all.pieces
  obtain ⟨f,fw,fs,_⟩ := reps.mp r
  let X := f 0
  have xr : X ⊆ R := fs 0
  have ys := subset_union_left.trans sub
  have xs := xr.trans (subset_union_right.trans sub)
  have yx := sep.mono_right xr
  obtain ⟨s,t⟩ := disjoint_union_left.mp safe
  obtain ⟨su,sv⟩ := disjoint_union_right.mp s
  obtain ⟨tu,tv⟩ := disjoint_union_right.mp t
  have inc : Y ⊆ (C e u ∪ Y) \ C e u :=
    subset_sdiff.mpr ⟨subset_union_right,su.mono_left ys⟩
  rcases branches h n (y.up inc) subset_union_left (fw 0)
      (disjoint_union_right.mpr ⟨su.mono_left xs,yx.symm⟩) (sv.mono_left xs)
      (disjoint_union_left.mpr ⟨(h.cut e).1 uv,sv.mono_left ys⟩) with w|w
  · exact w.up (union_subset (union_subset_union (Subset.refl _) ys) (xs.trans subset_union_right))
  have a3 : P W (Y ∪ T) [a,a,a] := y.join (one q) (off.mono_left ys)
  have xy : Disjoint (Y ∪ T) (C e v ∪ X) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨sv.mono_left ys,yx⟩,
      disjoint_union_right.mpr ⟨tv,off.symm.mono_right xs⟩⟩
  have prot : Disjoint ((Y ∪ T) ∪ (C e v ∪ X)) (C e u) := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨su.mono_left ys,tu⟩,
      disjoint_union_left.mpr ⟨(h.cut e).1 uv.symm,su.mono_left xs⟩⟩
  exact (h.exclude prot (from311 h.toBlocked n prot (a3.join w xy))).elim

end
end MmsThreeSide

open Finset MmsNext MmsGuard MmsRotate MmsShield

theorem mms_two_reserve_three_slots {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ j, x ∈ C i j)
    (localWin : ∀ i S, W i S → ∃ j, S ⊆ C i j)
    (simple : ∀ i j X Y, X ⊆ C i j → Y ⊆ C i j → W i X → W i Y → Disjoint X Y → False)
    (no44 : ∀ i j : Fin 5, i ≠ j →
      ¬ mms_pack_slots W ∅ Finset.univ ([i,i,i,i,j,j,j,j].map fun x => (x,false)))
    (a b c d e u v : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (uv : u ≠ v) (S T : Finset α)
    (p : mms_pack_slots W ∅ S [(a,false),(a,false),(a,false)]) (q : W a T)
    (off : Disjoint S T) (safe : Disjoint (S ∪ T) (C e u ∪ C e v)) :
    mms_pack_slots W ∅ (C e u ∪ S) [(b,false),(c,false)] ∨
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ Finset.univ ([a,a,b,b,c,c,d].map fun x => (x,false)) := by
  by_contra no
  have h : Rigid W C :=
    ⟨⟨cut,ne,fun w => no (.inr (.inl w)),fun i j k l ij ik il jk jl kl w =>
      no (.inr (.inr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,w⟩))⟩,cov,localWin,simple,no44⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact no (.inl (MmsThreeSide.pair h n uv p q off safe))
