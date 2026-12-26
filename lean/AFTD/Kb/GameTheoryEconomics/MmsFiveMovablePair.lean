import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFourMixedCutPacking
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightReplacement
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_five_movable_pair

Topic: fair_division   Node: 294d7fb346fd

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. Local form of the reserve criterion. The common-pool version is obstructed by a grid.

Three rows have five disjoint cut classes each. There are two further rows with arbitrary winning predicates. A pool contains disjoint wins of the first three rows with multiplicities 2,1,0 in some order, and the last two rows have disjoint wins outside. For every disjoint pair of wins of different first rows inside the pool, there are two different labels of the third row such that the last two rows can win disjointly avoiding the pair and the whole label class, separately for each label. Then all five rows have disjoint wins.
-/

namespace MmsMovable
open Finset
variable {α : Type} [DecidableEq α]

def Pair (R V : Finset α → Prop) (Z : Finset α) : Prop :=
  ∃ H L, R H ∧ V L ∧ Disjoint H L ∧ Z = H ∪ L

def Outside (R V : Finset α → Prop) (G : Finset α) : Prop :=
  ∃ Z, Pair R V Z ∧ Disjoint G Z

theorem finish {W : Fin 3 → Finset α → Prop} {R V : Finset α → Prop}
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {X Y Z G : Finset α} (x : W i X) (y : W j Y) (z : W k Z)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ G) (sy : Y ⊆ G) (sz : Z ⊆ G) (out : Outside R V G) :
    MmsReserveFour.Good W (Pair R V) := by
  obtain ⟨H,u,d⟩ := out
  exact MmsReserveFour.finish ij ik jk x y z u xy xz yz
    (d.mono_left sx) (d.mono_left sy) (d.mono_left sz)
end MmsMovable

open MmsMovable Finset

theorem mms_five_movable_pair {α : Type} [DecidableEq α]
    {W : Fin 3 → Finset α → Prop} {R V : Finset α → Prop}
    {C : Fin 3 → Fin 5 → Finset α} (cut : mms_cut_blocks W C)
    (G : Finset α) (out : Outside R V G)
    (mov : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∀ S T, S ⊆ G → T ⊆ G → W i S → W j T → Disjoint S T →
      ∃ a b, a ≠ b ∧ Outside R V (S ∪ T ∪ C k a) ∧ Outside R V (S ∪ T ∪ C k b))
    {i j : Fin 3} (ij : i ≠ j) {S T U : Finset α}
    (s : S ⊆ G) (t : T ⊆ G) (u : U ⊆ G)
    (ws : W i S) (wt : W i T) (wu : W j U)
    (st : Disjoint S T) (su : Disjoint S U) (tu : Disjoint T U) :
    MmsReserveFour.Good W (Pair R V) := by
  by_contra bad
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    have aux : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
    exact aux i j
  apply mms_three_tight_replacement W C G (fun i => (cut i).1) _ _ i j k ij ik jk S T U
    s t u ws wt wu st su tu
  · intro i j k ij ik jk A B D a b d x y z ab ad bd
    exact bad (finish ij ik jk x y z ab ad bd a b d out)
  · intro i j k ij ik jk A B a b x y ab
    obtain ⟨l,m,lm,p,q⟩ := mov i j k ij ik jk A B a b x y ab
    have force {r : Fin 5} (h : Outside R V (A ∪ B ∪ C k r)) :
        W k (C k r ∩ (A ∪ B)) := by
      rcases (cut k).2 r (A ∪ B) with w|w
      · exact w
      exact (bad (finish ij ik jk x y w ab
        (Disjoint.mono_left subset_union_left disjoint_sdiff)
        (Disjoint.mono_left subset_union_right disjoint_sdiff)
        (subset_union_left.trans subset_union_left)
        (subset_union_right.trans subset_union_left)
        (sdiff_subset.trans subset_union_right) h)).elim
    exact ⟨l,m,lm,force p,force q⟩
