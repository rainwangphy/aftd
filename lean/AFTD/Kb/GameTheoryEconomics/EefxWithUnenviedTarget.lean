import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicHittingForward
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# eefx_with_unenvied_target

Topic: fair_division   Node: ca1bd7d0604b

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Combine arXiv:2405.14463 Section 3 with the reverse question of arXiv:2612.44756 Section 5. The two permutations on the deficient set can differ.

For arbitrary monotone goods and any designated agent r there is a complete EEFX allocation giving r at least her full maximin share. Further, the other goods can be redistributed with r’s bundle unchanged so every other agent weakly prefers her new bundle to the whole bundle of r. The latter comparison requires no deletion. The designated agent is chosen in advance and the guarantee is for one target at a time.
-/

namespace JointCut
open Finset
open scoped Classical
variable {n m : ℕ}

lemma chooseSlot (v : ProfileM n m) (P : PartsM n m) (B : Finset (Fin n))
    (r : Fin n) (hr : r ∈ B) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, i ∉ B → p i = i) ∧ ∀ i ∈ B, i ≠ r →
      v i (P (p r)) ≤ v i (P (p i)) := by
  let C := univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, i ∉ B → p i = i)
  let w (p : Equiv.Perm (Fin n)) := ∑ i ∈ B.erase r, v i (P (p i))
  obtain ⟨p,hp,top⟩ := exists_max_image C w
    ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have fixed := (mem_filter.mp hp).2
  refine ⟨p,fixed,?_⟩
  intro i hi ne
  by_contra! gt
  let q := (Equiv.swap i r).trans p
  have fix (j) (ni : j ≠ i) (nr : j ≠ r) : q j = p j := by
    simp [q,Equiv.swap_apply_def,ni,nr]
  have cq : q ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
    exact (fix j (ne_of_mem_of_not_mem hi hj).symm (ne_of_mem_of_not_mem hr hj).symm).trans
      (fixed j hj)
  have iq : v i (P (p i)) < v i (P (q i)) := by simpa [q] using gt
  refine (top q cq).not_gt (sum_lt_sum ?_ ⟨i,mem_erase.mpr ⟨ne,hi⟩,iq⟩)
  intro j hj
  by_cases ji : j = i
  · subst j
    exact iq.le
  rw [fix j ji (mem_erase.mp hj).1]

def Ready (v : ProfileM n m) (r : Fin n) (σ : Fin m → Fin n) : Prop :=
  (∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of σ i)) ∧
  ∃ τ : Fin m → Fin n, bundle_of τ r = bundle_of σ r ∧
    ∀ i, i ≠ r → v i (bundle_of σ r) ≤ v i (bundle_of τ i)

lemma complete (r : Fin n) {X : PartsM n m} (d : EpistemicHit.Apart X) :
    ∃ P, Part P ∧ ∀ i, X i ⊆ P i := by
  let P := Function.update X r (X r ∪ (univ \ univ.biUnion X))
  have pr : P r = X r ∪ (univ \ univ.biUnion X) := Function.update_self _ _ _
  have po (i) (ne : i ≠ r) : P i = X i := Function.update_of_ne ne _ _
  have more (i) : X i ⊆ P i := by
    by_cases e : i = r
    · subst i; rw [pr]; exact subset_union_left
    · rw [po i e]
  have ds (j) (ne : j ≠ r) : Disjoint (P r) (P j) := by
    rw [pr,po _ ne]
    refine disjoint_union_left.mpr ⟨d _ _ ne.symm,disjoint_left.mpr ?_⟩
    intro g h hg
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j,mem_univ _,hg⟩)
  refine ⟨P,⟨?_,?_⟩,more⟩
  · intro i j ne
    by_cases ei : i = r
    · subst i; exact ds j ne.symm
    by_cases ej : j = r
    · subst j; exact (ds i ne).symm
    rw [po _ ei,po _ ej]
    exact d i j ne
  · intro g
    by_cases h : g ∈ univ.biUnion X
    · obtain ⟨i,_,hg⟩ := mem_biUnion.mp h
      exact ⟨i,more i hg⟩
    · exact ⟨r, by rw [pr]; exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)⟩

theorem hit (v : ProfileM n m) (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n) :
    EpistemicHit.Hits (Ready v r) r := by
  intro W dw
  obtain ⟨P,hp,more⟩ := complete r dw
  let E (i j) := is_alpha_eefx_bundle (v i) n 1 (P j)
  obtain ⟨B,rb,_,p,_,_,avoid,rematch⟩ := epistemic_slot_matching univ r (mem_univ _) E
  let X := P ∘ p
  have hx : Part X := permute hp p
  obtain ⟨f,fix,top⟩ := chooseSlot v X B r rb
  obtain ⟨q,fixed,qr,paid⟩ := rematch (f r) (kept fix r rb)
  have reject : Reject v X (univ \ B) := by
    intro i hi j hj acc
    have jb : j ∈ B := by
      by_contra h
      exact hj (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact avoid i (mem_univ _) (mem_sdiff.mp hi).2 j jb acc.1
  obtain ⟨Z,hz,lock,sol⟩ := epistemic_residual_extension hv _ _ hx reject
  have eq (j) (hj : j ∈ B) : Z j = X j := lock j (fun h => (mem_sdiff.mp h).2 hj)
  have a := permute hz q
  have b := permute hz f
  obtain ⟨σ,hs⟩ := EpistemicBridge.realize _ a.1 a.2
  obtain ⟨τ,ht⟩ := EpistemicBridge.realize _ b.1 b.2
  have sr : bundle_of σ r = X (f r) := by
    rw [hs,Function.comp_apply,qr,eq _ (kept fix r rb)]
  refine ⟨p (f r),σ,⟨?_,τ,?_,?_⟩,by rw [sr]; exact more _⟩
  · intro i ne
    rw [hs,Function.comp_apply]
    by_cases ib : i ∈ B
    · rw [eq _ (kept fixed i ib)]
      exact paid i ib ne
    · rw [fixed i ib]
      exact (sol i (mem_sdiff.mpr ⟨mem_univ _,ib⟩)).1
  · rw [sr,ht,Function.comp_apply,eq _ (kept fix r rb)]
  · intro i ne
    rw [sr,ht,Function.comp_apply]
    by_cases ib : i ∈ B
    · rw [eq _ (kept fix i ib)]
      exact top i ib ne
    · rw [fix i ib]
      exact (sol i (mem_sdiff.mpr ⟨mem_univ _,ib⟩)).2 (f r)
        (fun no => (mem_sdiff.mp no).2 (kept fix r rb))

end JointCut

theorem eefx_with_unenvied_target {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n) :
    ∃ σ : Fin m → Fin n, is_alpha_eefx_allocation v 1 σ ∧
      maximin_share (v r) n ≤ v r (bundle_of σ r) ∧
      ∃ τ : Fin m → Fin n, bundle_of τ r = bundle_of σ r ∧
        ∀ i, i ≠ r → v i (bundle_of σ r) ≤ v i (bundle_of τ i) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ k =>
    obtain ⟨σ,ok,mms,h⟩ := epistemic_hitting_forward r (JointCut.hit v hv r) _ (hv r)
    refine ⟨σ,?_,mms,ok.2⟩
    intro i
    by_cases hi : i = r
    · subst i; exact h
    · exact ok.1 i hi
