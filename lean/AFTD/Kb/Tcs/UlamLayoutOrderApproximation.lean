import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity
import AFTD.Kb.Tcs.UlamLayoutCutCoordinates
import AFTD.Kb.Tcs.UlamCutAverage
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# ulam_layout_order_approximation

Topic: combinatorics   Node: c83bbd2766bc

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For each t≥39 there exists a positive real C uniform in n. Given any t marks S, enumerate the ordinary letters by an embedding e. For any sets A,B of layout representatives with UGapOrbit.Forces S A B, let a,b denote the respective densities of their full lifts to words. Then a≤b, and there exists a family H of ordinary orders such that the density of disagreement between membership in the full lift of A and membership of the e-projection in H is at most C times b−a. The forcing condition requires B to contain every linked neighbor of A.
-/

set_option maxHeartbeats 1000000
namespace UGapOrbit
open Finset UBound UGapSpin UGapNeighbors
open scoped Classical
noncomputable section
variable {n d t : ℕ} {S : Pool n}

def Forces (S : Pool n) (A B : Fam n) : Prop :=
  A ⊆ reps S ∧ B ⊆ reps S ∧
  ∀ p ∈ A, ∀ q ∈ reps S, UGapNeighbors.Linked S p q → q ∈ B

lemma back {A B : Fam n} (f : Forces S A B) : Forces S (reps S \ B) (reps S \ A) := by
  refine ⟨sdiff_subset,sdiff_subset,?_⟩
  intro q hq p hp edge
  obtain ⟨qr,qb⟩ := mem_sdiff.mp hq
  refine mem_sdiff.mpr ⟨hp,fun pa => qb (f.2.2 _ pa _ qr ?_)⟩
  intro a b u v h
  have sn : S.card ≤ n := by simpa using card_le_univ S
  have e := dist_symm a b univ
  rw [dist_univ,dist_univ] at e
  exact (edge b a v u (by omega)).symm

def error (e : Fin d ↪ Fin n) (A : Fam n) (H : Fam d) : Fam n :=
  univ.filter fun w => ¬ (w ∈ A ↔ UGapRestrict.proj e w ∈ H)

lemma error_iff {e : Fin d ↪ Fin n} {A : Fam n} {H : Fam d} {w : Word n} :
    w ∈ error e A H ↔ ¬ (w ∈ A ↔ UGapRestrict.proj e w ∈ H) := by
  simp [error]

lemma swap {e : Fin d ↪ Fin n} (im : univ.image e = univ \ S) (w : Word n) :
    UGapRestrict.proj e (UGapMass.canon S w) = UGapRestrict.proj e w := by
  apply fill _ _ ∅ _ (by simp)
  intro x _ y _
  have out (j) : e j ∉ S := by
    have h := mem_image_of_mem e (mem_univ j)
    rw [im] at h
    exact (mem_sdiff.mp h).2
  rw [UGapRestrict.proj_lt,UGapRestrict.proj_lt,
    UGapMass.agree S w _ (out x),UGapMass.agree S w _ (out y)]

lemma pull_count {α : Type} [Fintype α] (g : α ≃ ↥(reps S))
    (A : Fam n) (sub : A ⊆ reps S) :
    (univ.filter (fun z => (g z).val ∈ A)).card = A.card := by
  refine card_bij (fun z _ => (g z).val) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => g.injective (Subtype.ext e)) ?_
  intro w hw
  exact ⟨g.symm ⟨w,sub hw⟩,mem_filter.mpr ⟨mem_univ _,by simp [hw]⟩,by simp⟩

lemma path {α : Type} [Fintype α] (g : α × UGapCuts.Profile d t ≃ ↥(reps S))
    (J : ↥(reps S) ≃ ↥(reps S)) (js : ∀ a x y, x = y ∨ UGapCuts.Near x y →
      UGapNeighbors.Linked S (g (a,x)).val (J (g (a,y))).val)
    {A B : Fam n} (force : Forces S A B) :
    let U := univ.filter (fun z => (g z).val ∈ A)
    ∃ V : Finset (α × UGapCuts.Profile d t), V.card + A.card = B.card ∧
      ∀ a x y, (a,x) ∈ U → (a,y) ∉ U → UGapCuts.Near x y → (a,y) ∈ V := by
  intro U
  let W := univ.filter (fun z => (J (g z)).val ∈ B)
  have sub : U ⊆ W := by
    rintro ⟨a,x⟩ h
    exact mem_filter.mpr ⟨mem_univ _,force.2.2 _ (mem_filter.mp h).2 _ (J _).property
      (js _ _ _ (.inl rfl))⟩
  refine ⟨W \ U,?_,?_⟩
  · have c : U.card = A.card := pull_count g _ force.1
    have w : W.card = B.card := pull_count (g.trans J) _ force.2.1
    rw [← c,card_sdiff_add_card_eq_card sub,w]
  intro a x y h k near
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,force.2.2 _
    (mem_filter.mp h).2 _ (J _).property (js a x y (.inr near))⟩,k⟩

lemma positive (S : Pool n) : 0 < ((reps S).card : ℝ) := by
  obtain ⟨p,h,_⟩ := rep_full S 1
  exact_mod_cast card_pos.mpr ⟨p,h⟩

end
end UGapOrbit
open Finset UBound UGapOrbit UGapSpin UGapNeighbors UGapMass UVote
open scoped Classical

theorem ulam_layout_order_approximation (t : ℕ) (ht : 39 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t →
    ∃ e : Fin (n-t) ↪ Fin n, univ.image e = univ \ S ∧
      ∀ A B : Fam n, UGapOrbit.Forces S A B →
        UVote.density (UGapMass.up S A) ≤ UVote.density (UGapMass.up S B) ∧
        ∃ H : Fam (n-t), UVote.density (UGapOrbit.error e (UGapMass.up S A) H) ≤
          C * (UVote.density (UGapMass.up S B) - UVote.density (UGapMass.up S A)) := by
  obtain ⟨C,cp,avg⟩ := ulam_cut_average t
  refine ⟨C,by exact_mod_cast cp,?_⟩
  intro n S st
  obtain ⟨e,g,J,im,eq,js⟩ := ulam_layout_cut_coordinates S st rfl ht
  refine ⟨e,im,?_⟩
  intro A B f
  let U := univ.filter (fun z => (g z).val ∈ A)
  obtain ⟨V,size,h⟩ := UGapOrbit.path g J js f
  obtain ⟨H,small⟩ := avg _ _ U V h
  let E := (reps S).filter fun p => ¬ (p ∈ A ↔ UGapRestrict.proj e p ∈ H)
  have same : UGapOrbit.error e (UGapMass.up S A) H = UGapMass.up S E := by
    ext w
    rw [UGapOrbit.error_iff,UGapMass.mem_up,UGapMass.mem_up,← UGapOrbit.swap im w]
    simp [E,UGapMass.mem]
  have lim : E.card ≤ C * V.card := by
    rw [← UGapOrbit.pull_count g E (filter_subset _ _)]
    refine le_trans (le_of_eq (congrArg Finset.card ?_)) small
    ext ⟨a,x⟩
    simp [U,E,eq]
  have pos := UGapOrbit.positive S
  rw [ulam_canonical_layout_density S A f.1,ulam_canonical_layout_density S B f.2.1]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show A.card ≤ B.card by omega)) pos.le,H,?_⟩
  rw [same,ulam_canonical_layout_density S E (filter_subset _ _),← sub_div,← mul_div_assoc]
  have vs : (V.card : ℝ) + A.card = B.card := by exact_mod_cast size
  apply div_le_div_of_nonneg_right _ pos.le
  rw [show (B.card : ℝ) - A.card = V.card by linarith]
  exact_mod_cast lim
