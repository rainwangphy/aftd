import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# epistemic_frozen_deletions

Topic: fair_division   Node: 033bdc3a3cd5

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. For the deletion menu of joint_epistemic_of_closed_menu. Weaken the frozen-bundle rejection invariant in epistemic_residual_extension for the exact reverse-payment threshold. A shortfall at the largest deletion leads to a partition exposing a low part.

Fix some bundles of a partition P and leave as many active slots as active agents, indexed by A. Assume for each active observer, each good removed from a fixed bundle and each repartition X of the active goods the following implication holds. If the resulting deletion value dominates every single deletion in X including those of fixed bundles, then every active part of X is worth at least that deletion value to the observer. Then one can repartition the active goods so that every active recipient has a global EEFX certificate at factor one and weakly prefers her new part to every deletion of every fixed bundle.
-/

namespace JointCut
open Finset
open scoped Classical
variable {n m : ℕ}

def Covers (v : ProfileM n m) (P : PartsM n m) (A : Finset (Fin n)) (i : Fin n)
    (X : Finset (Fin m)) : Prop :=
  is_alpha_eefx_bundle (v i) n 1 X ∧
    ∀ j, j ∉ A → ∀ g ∈ P j, v i ((P j).erase g) ≤ v i X

def NoShortfall (v : ProfileM n m) (P : PartsM n m) (A : Finset (Fin n)) : Prop :=
  ∀ i ∈ A, ∀ j, j ∉ A → ∀ g ∈ P j, ∀ X, Part X → (∀ k, k ∉ A → X k = P k) →
    (∀ k, ∀ h ∈ X k, v i ((X k).erase h) ≤ v i ((P j).erase g)) →
    ∀ t ∈ A, v i ((P j).erase g) ≤ v i (X t)

lemma reaches {v : ProfileM n m} {A : Finset (Fin n)} {P X : PartsM n m} (hx : Part X)
    (fixed : ∀ j, j ∉ A → X j = P j)
    (rej : NoShortfall v P A) (i : Fin n) (hi : i ∈ A)
    (fair : ∀ j ∈ A, ∀ k ∈ A, ∀ g ∈ X k, v i ((X k).erase g) ≤ v i (X j)) :
    ∀ j ∈ A, Covers v P A i (X j) := by
  intro j hj
  have high : ∀ l, l ∉ A → ∀ g ∈ P l, v i ((P l).erase g) ≤ v i (X j) := by
    intro l hl g hg
    by_contra! gt
    let U := univ.filter fun z : Fin n × Fin m => z.1 ∉ A ∧ z.2 ∈ P z.1
    let f := fun z : Fin n × Fin m => v i ((P z.1).erase z.2)
    obtain ⟨⟨r,d⟩,rd,top⟩ := U.exists_max_image f
      ⟨(l,g),mem_filter.mpr ⟨mem_univ _,hl,hg⟩⟩
    obtain ⟨nr,hd⟩ := (mem_filter.mp rd).2
    have best (k) (nk : k ∉ A) (h) (hh : h ∈ P k) :
        v i ((P k).erase h) ≤ v i ((P r).erase d) :=
      top (k,h) (mem_filter.mpr ⟨mem_univ _,nk,hh⟩)
    have w := gt.trans_le (best l hl g hg)
    apply w.not_ge
    apply rej i hi r nr d hd X hx fixed _ j hj
    intro k h hk
    by_cases a : k ∈ A
    · exact (fair j hj k a h hk).trans w.le
    rw [fixed k a] at hk ⊢
    exact best k a h hk
  refine ⟨forward v hx i j ?_,high⟩
  intro k g hg
  by_cases hk : k ∈ A
  · exact fair j hj k hk g hg
  rw [fixed k hk] at hg ⊢
  exact high _ hk _ hg

lemma inherit_floor {v : ProfileM n m} (hv : ∀ i, is_monotone_valuation (v i))
    {A B : Finset (Fin n)} {P Y : PartsM n m} (rej : NoShortfall v P A)
    (outside : ∀ j, j ∉ A → Y j = P j)
    (avoid : ∀ i ∈ A, i ∉ B → ∀ j ∈ B, ¬ Covers v P A i (Y j)) :
    NoShortfall v Y (A \ B) := by
  intro i hi j hj g hg X hx fixed all t ht
  obtain ⟨ia,ib⟩ := mem_sdiff.mp hi
  have keep (k) (hk : k ∉ A) : X k = P k :=
    (fixed k (fun h => hk (mem_sdiff.mp h).1)).trans (outside k hk)
  by_cases ja : j ∈ A
  · have sub := (hv i).2 _ _ (erase_subset g (Y j))
    apply False.elim
    apply avoid i ia ib j (by by_contra jb; exact hj (mem_sdiff.mpr ⟨ja,jb⟩))
    constructor
    · rw [← fixed j hj]
      apply forward v hx i j
      rw [fixed j hj]
      exact fun k h hh => (all k h hh).trans sub
    · intro l nl h hh
      rw [← keep l nl] at hh ⊢
      exact (all l h hh).trans sub
  · rw [outside j ja] at hg all ⊢
    exact rej i ia j ja g hg X hx keep all t (mem_sdiff.mp ht).1

end JointCut

open JointCut Finset
open scoped Classical

theorem epistemic_frozen_deletions {n m : ℕ} {v : ProfileM n m} (hv : ∀ i, is_monotone_valuation (v i))
    (A : Finset (Fin n)) (P : PartsM n m) (hp : Part P) (rej : NoShortfall v P A) :
    ∃ X, Part X ∧ (∀ i, i ∉ A → X i = P i) ∧ ∀ i ∈ A, Covers v P A i (X i) := by
  induction A using Finset.strongInductionOn generalizing P with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨r,hr⟩ := ha
      obtain ⟨Z,hz,fix,bal⟩ := divide _ (hv r) A P hp
      let E (i j : Fin n) := Covers v P A i (Z j)
      obtain ⟨B,hb,ba,p,fr,good,avoid,_⟩ := epistemic_slot_matching A r hr E
      let Y := Z ∘ p
      have outside (j) (hj : j ∉ A) : Y j = P j := by
        dsimp [Y]
        rw [fr j hj,fix j hj]
      have reject := inherit_floor (B := B) hv rej outside avoid
      have smaller : A \ B ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hr)).2 hb⟩
      obtain ⟨X,hx,lock,paid⟩ := ih _ smaller Y (permute hz p) reject
      refine ⟨X,hx,fun i ni => (lock i (fun h => ni (mem_sdiff.mp h).1)).trans (outside i ni),?_⟩
      intro i hi
      by_cases ib : i ∈ B
      · rw [lock i (fun h => (mem_sdiff.mp h).2 ib)]
        by_cases ir : i = r
        · subst i
          exact reaches hz fix rej r hr bal (p r) (kept fr r hr)
        · exact good i ib ir
      · have acc := paid i (mem_sdiff.mpr ⟨hi,ib⟩)
        refine ⟨acc.1,fun j nj => ?_⟩
        rw [← outside j nj]
        exact acc.2 j (fun h => nj (mem_sdiff.mp h).1)
    · exact ⟨P,hp,fun _ _ => rfl,fun i hi => (ha ⟨i,hi⟩).elim⟩
