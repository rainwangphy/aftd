import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutGap
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutOne
import AFTD.Kb.GameTheoryEconomics.BalancedNestedCutPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall

/-!
# balanced_ternary_reserve

Topic: fair_division   Node: 9ee2bc6b26d0

Provenance: helper lemma. OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the two-minimum, marked-tight-set argument in the campaign notes marked.md on the first saturated family of cuts. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

For n agents including two distinct agents s and t, let t have at most three real values and all other agents except s at most two each, with no restriction on s. Some complete balanced partition of the m items has fixed remainders after at most one deletion per slot. For every slot z there is a permutation assigning s to z such that each other agent can delete at most one item from its assigned slot and value what remains at least as highly as every fixed remainder.
-/

set_option maxHeartbeats 1400000
open Finset CutPack E3130 CutSwitch
open BDel (balanced near self_near)
namespace CutSwitch
variable {n m : ℕ}

lemma select_cut (s t : Fin n) (same : s ≠ t) (v : Fin n → Finset (Fin m) → ℝ)
    (p : Tests n m) (owner : Fin n → Fin n) (agree : owner s = owner t)
    (cover : ∀ i, i ≠ s → ∀ X, (∀ Y, v i X ≤ v i Y) ∨
      ∃ a, owner a = i ∧ p a X ∧ ∀ Y, p a Y → v i X ≤ v i Y)
    {σ : Menu n m} {B : Fin n → Finset (Fin m)}
    (strict : ∀ S : Finset (Fin n), S.Nonempty → (t ∉ S ∨ s ∉ S) →
        (∀ i ∈ S, active p B i) → S.card < (nb (edges p σ) S).card)
    (W : Finset (Fin n)) (ns : s ∉ W) (ne : W.Nonempty) :
    W.card < (nb (willing v σ B) W).card := by
  classical
  by_cases wide : ∃ i ∈ W, ∀ j, j ∈ willing v σ B i
  · obtain ⟨i,hi,all⟩ := wide
    apply card_lt_card
    exact ⟨fun j _ => incl hi (all j),fun h => ns (h (incl hi (all s)))⟩
  have pick (i) : ∃ a, i ∈ W → owner a = i ∧ active p B a ∧ edges p σ a ⊆ willing v σ B i := by
    by_cases hi : i ∈ W
    · obtain ⟨j,_,mx⟩ := exists_max_image univ (fun j => v i (B j)) ⟨s,mem_univ _⟩
      rcases cover i (fun e => ns (e ▸ hi)) (B j) with low|⟨a,ha,pos,bnd⟩
      · exact False.elim (wide ⟨i,hi,fun u => willing_iff.mpr
          ⟨_,self_near _,fun b => (mx b (mem_univ _)).trans (low _)⟩⟩)
      refine ⟨a,fun _ => ⟨ha,⟨j,pos⟩,fun u hu => ?_⟩⟩
      obtain ⟨Y,hy,ok⟩ := (mem_edges p).mp hu
      exact willing_iff.mpr ⟨Y,hy,fun b => (mx b (mem_univ _)).trans (bnd Y ok)⟩
    exact ⟨s,fun hi' => (hi hi').elim⟩
  choose f w using pick
  have inj : Set.InjOn f W := by
    intro i hi j hj e
    exact (w i hi).1.symm.trans ((congrArg owner e).trans (w j hj).1)
  have miss : t ∉ W.image f ∨ s ∉ W.image f := by
    by_contra! both
    obtain ⟨i,hi,fi⟩ := mem_image.mp both.1
    obtain ⟨j,hj,fj⟩ := mem_image.mp both.2
    have io := (w i hi).1
    have jo := (w j hj).1
    rw [fi] at io
    rw [fj,agree] at jo
    exact same (fj.symm.trans ((congrArg f (jo.symm.trans io)).trans fi))
  have active' (x) (hx : x ∈ W.image f) : active p B x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (w i hi).2.1
  have lt := strict _ (ne.image f) miss active'
  rw [card_image_iff.mpr inj] at lt
  refine lt_of_lt_of_le lt (card_le_card ?_)
  intro j hj
  obtain ⟨x,hx,xj⟩ := mem_biUnion.mp hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact incl hi ((w i hi).2.2 xj)

end CutSwitch

theorem balanced_ternary_reserve {n m : ℕ} (s t : Fin n) (st : s ≠ t)
    (v : Fin n → Finset (Fin m) → ℝ)
    (three : ∃ l u w : ℝ, l ≤ u ∧ u ≤ w ∧ ∀ X, v t X = l ∨ v t X = u ∨ v t X = w)
    (two : ∀ i, i ≠ s → i ≠ t → ∃ l u : ℝ, l ≤ u ∧ ∀ X, v i X = l ∨ v i X = u) :
    ∃ (σ : Menu n m) (B : Fin n → Finset (Fin m)),
      balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ z : Fin n, ∃ π : Equiv.Perm (Fin n), π s = z ∧
        ∀ i, i ≠ s → ∃ X, near (bundle_of σ (π i)) X ∧ ∀ j, v i (B j) ≤ v i X := by
  classical
  obtain ⟨x,y,z,xy,yz,tot⟩ := three
  have select (i) : ∃ l u : ℝ, l ≤ u ∧ (i ≠ s → i ≠ t → ∀ X, v i X = l ∨ v i X = u) := by
    by_cases h : i = s ∨ i = t
    · exact ⟨0,0,le_rfl,fun a b => (h.elim a b).elim⟩
    obtain ⟨l,u,le,vs⟩ := two i (not_or.mp h).1 (not_or.mp h).2
    exact ⟨l,u,le,fun _ _ => vs⟩
  choose l u le vals using select
  let owner (i : Fin n) := if i = s then t else i
  let threshold (i : Fin n) := if i = s then z else if i = t then y else u i
  let p : Tests n m := fun i X => threshold i ≤ v (owner i) X
  have owner_t : owner t = t := by simp [owner]
  have owner_s : owner s = t := by simp [owner]
  have top (X) : p s X ↔ z ≤ v t X := by simp [p,threshold,owner]
  have mid (X) : p t X ↔ y ≤ v t X := by simp [p,threshold,owner,st.symm]
  have nested (X) (h : p s X) : p t X := (mid X).mpr (yz.trans ((top X).mp h))
  have cover (i) (is : i ≠ s) (X) : (∀ Y, v i X ≤ v i Y) ∨
      ∃ a, owner a = i ∧ p a X ∧ ∀ Y, p a Y → v i X ≤ v i Y := by
    by_cases it : i = t
    · subst i
      rcases tot X with h|h|h
      · left
        intro Y
        rw [h]
        rcases tot Y with e|e|e
        · exact e.ge
        · exact xy.trans e.ge
        exact (xy.trans yz).trans e.ge
      · exact Or.inr ⟨t,owner_t,(mid X).mpr h.ge,fun Y hY => h.le.trans ((mid Y).mp hY)⟩
      exact Or.inr ⟨s,owner_s,(top X).mpr h.ge,fun Y hY => h.le.trans ((top Y).mp hY)⟩
    rcases vals i is it X with h|h
    · left
      intro Y
      rw [h]
      rcases vals i is it Y with e|e
      · exact e.ge
      exact (le i).trans e.ge
    have eq (Y) : p i Y ↔ u i ≤ v i Y := by simp [p,owner,threshold,is,it]
    exact Or.inr ⟨i,by simp [owner,is],(eq X).mpr h.ge,fun Y hY => h.le.trans ((eq Y).mp hY)⟩
  obtain ⟨σ,B,bal,hB,hall⟩ := balanced_nested_cut_packing p t s st.symm nested
  have ss := select_cut s t st v p owner (owner_s.trans owner_t.symm) cover hall
  exact ⟨σ,B,bal,hB,after_loss s v ss⟩
