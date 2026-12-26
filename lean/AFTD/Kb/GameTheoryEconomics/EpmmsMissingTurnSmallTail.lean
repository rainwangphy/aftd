import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnCeiling
import AFTD.Kb.GameTheoryEconomics.EpmmsReverseLowItem
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnTrace
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy

/-!
# epmms_missing_turn_small_tail

Topic: fair_division   Node: 1ce4ed29dbcb

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Let K be rejected inside B with X, write T for the price of A with Y, and put W=max(price K,T minus price X). Under the missing-turn assumptions, if g in A lifts Y strictly above X, all Y goods individually priced at most 2W minus T together cost strictly less than the price of Y with g minus W.
-/

set_option maxHeartbeats 2200000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B X Y K S R U : Goods m} {v : Fin m → ℝ} {w : ℝ}

noncomputable def border (v : Fin m → ℝ) (X K R : Goods m) :=
  max (worth v K) (worth v R - worth v X)

lemma cutSide (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i) (p : four A B X Y)
    (mm : missing (u a) X) (bx : worth (u a) X ≤ worth (u a) B)
    (rx : ¬takes u a X) (no : ¬ double u a (B ∪ X)) (ks : K ⊆ B ∪ X) (kn : ¬ takes u a K) :
    ∀ S ⊆ A ∪ Y, (worth (u a) X < worth (u a) S →
      border (u a) X K (A ∪ Y) < worth (u a) S) ∧
      (border (u a) X K (A ∪ Y) < worth (u a) S ∨
       worth (u a) S < worth (u a) (A ∪ Y) - border (u a) X K (A ∪ Y)) := by
  obtain ⟨_,_,_,_,h⟩ := epmms_missing_turn_ceiling u hu a A B X Y p mm bx rx no
  have hi (T) (s : T ⊆ A ∪ Y) (t : worth (u a) X < worth (u a) T) :
      border (u a) X K (A ∪ Y) < worth (u a) T := by
    have z : four B T ((A ∪ Y) \ T) X := by
      intro j
      have q := p j
      have k : j ∈ T → j ∈ A ∪ Y := @s j
      simp only [mem_union,mem_sdiff] at k ⊢
      grind
    have l := lt_of_not_ge (fun m => mm ⟨_,_,_,z,bx,t.le,m⟩)
    exact max_lt ((h K ks kn).2 _ s t) (by linarith only [l,worth_diff (u a) s])
  intro S s
  refine ⟨hi S s,?_⟩
  rcases lt_or_ge (worth (u a) X) (worth (u a) S) with k|k
  · exact Or.inl (hi _ s k)
  have t := E3130.Reverse.noSmallRest hu (swapIndex e) p.ab bx no s k
  exact Or.inr (by linarith only [hi _ sdiff_subset t,worth_diff (u a) s])

lemma removeLight
    (split : ∀ Z ⊆ R, w < worth v Z ∨ worth v Z < worth v R - w)
    (s : S ⊆ R) (hi : w < worth v S)
    (h : U ⊆ S) (tiny : ∀ g ∈ U, v g ≤ 2*w - worth v R) :
    w + worth v U < worth v S := by
  induction U using Finset.induction_on with
  | empty => simpa [worth,additive_valuation] using hi
  | @insert g U ng ih =>
    obtain ⟨_,ss⟩ := insert_subset_iff.mp h
    have le := ih ss (fun i m => tiny i (mem_insert_of_mem m))
    have sm := tiny g (mem_insert_self _ _)
    have val : worth v (insert g U) = v g + worth v U := sum_insert ng
    rcases split (S \ insert g U) (sdiff_subset.trans s) with x|x <;>
      linarith only [x,worth_diff v h,sm,le,val]
end E3130.Joint

theorem epmms_missing_turn_small_tail {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y : Goods m) (p : four A B X Y) (mm : missing (u a) X)
    (bx : worth (u a) X ≤ worth (u a) B) (rx : ¬takes u a X)
    (no : ¬ double u a (B ∪ X)) (K : Goods m) (ks : K ⊆ B ∪ X) (kn : ¬takes u a K)
    (g : Fin m) (ga : g ∈ A) (high : worth (u a) X < worth (u a) Y + u a g)
    (U : Goods m) (sy : U ⊆ Y)
    (small : ∀ j ∈ U, u a j ≤ 2 * border (u a) X K (A ∪ Y) - worth (u a) (A ∪ Y)) :
    border (u a) X K (A ∪ Y) + worth (u a) U < worth (u a) Y + u a g := by
  have gy := disjoint_left.mp p.cd.bc.dj ga
  have cost : worth (u a) (insert g Y) = worth (u a) Y + u a g :=
    (sum_insert gy).trans (add_comm _ _)
  have ss : insert g Y ⊆ A ∪ Y := insert_subset_iff.mpr ⟨mem_union_left _ ga,subset_union_right⟩
  have h := cutSide hu e p mm bx rx no ks kn
  rw [← cost] at high ⊢
  exact removeLight (fun _ k => (h _ k).2) ss ((h _ ss).1 high)
    (sy.trans (subset_insert _ _)) small
