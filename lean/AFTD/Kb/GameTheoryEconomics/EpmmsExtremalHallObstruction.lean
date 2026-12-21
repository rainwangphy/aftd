import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epmms_extremal_hall_obstruction

Topic: fair_division   Node: 17f284d249d4

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Let each object have a set of voters. Consider a nonempty finite collection of families, none of which satisfies Hall. In a family, a peak is a subfamily of maximum deficiency, defined as the number of objects minus the number of their voters. Fix a set of voters contained in the neighborhood of some peak. Among peaks containing these voters in their neighborhood choose one with the most voters and then least deficiency. Its family has a nonempty least peak contained in this one.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
def gap (d : B → Finset I) (T : Finset B) : ℤ := T.card - (nb d T).card
def peak (d : B → Finset I) (P T : Finset B) :=
  T ⊆ P ∧ ∀ U ⊆ P, gap d U ≤ gap d T
def crown (d : B → Finset I) (C : Finset (Finset B)) (P T K : Finset B) :=
  P ∈ C ∧ peak d P T ∧ 0 < gap d T ∧ peak d P K ∧ K.Nonempty ∧
  (∀ U, peak d P U → K ⊆ U) ∧
  (∀ Q ∈ C, ∀ V, peak d Q V → nb d T ⊆ nb d V → (nb d V).card ≤ (nb d T).card) ∧
  ∀ Q ∈ C, ∀ V, peak d Q V → nb d T ⊆ nb d V → (nb d V).card = (nb d T).card → gap d T ≤ gap d V

lemma supergap (d : B → Finset I) (U V : Finset B) :
    gap d U + gap d V ≤ gap d (U ∪ V) + gap d (U ∩ V) := by
  have h := card_le_card (show nb d (U ∩ V) ⊆ nb d U ∩ nb d V from
    subset_inter (E3130.mono d inter_subset_left) (E3130.mono d inter_subset_right))
  have e := card_union_add_card_inter (nb d U) (nb d V)
  have f := card_union_add_card_inter U V
  unfold gap
  rw [nb_union]
  omega

lemma has_peak (d : B → Finset I) (P : Finset B) : ∃ U, peak d P U := by
  obtain ⟨U,hu,mx⟩ := exists_max_image P.powerset (gap d)
    ⟨P,mem_powerset.mpr (Subset.refl _)⟩
  exact ⟨U,mem_powerset.mp hu,fun V hv => mx V (mem_powerset.mpr hv)⟩
end E3130

theorem epmms_extremal_hall_obstruction {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    (d : B → Finset I) (C : Finset (Finset B)) (S : Finset I)
    (init : ∃ Q ∈ C, ∃ V, peak d Q V ∧ S ⊆ nb d V)
    (bad : ∀ P ∈ C, ¬ halls d P) :
    ∃ P T K, crown d C P T K ∧ S ⊆ nb d T := by
  classical
  let D := univ.filter fun V : Finset B => ∃ Q ∈ C, peak d Q V ∧ S ⊆ nb d V
  have dn : D.Nonempty := by
    obtain ⟨Q,hQ,V,hV⟩ := init
    exact ⟨V,mem_filter.mpr ⟨mem_univ _,Q,hQ,hV⟩⟩
  obtain ⟨M,hm,mx⟩ := exists_max_image D (fun U => (nb d U).card) dn
  let E := D.filter fun U => (nb d U).card = (nb d M).card
  obtain ⟨T,he,mn⟩ := exists_min_image E (gap d) ⟨M,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨ht,eq⟩ := mem_filter.mp he
  obtain ⟨P,hp,tp,st⟩ := (mem_filter.mp ht).2
  let F := univ.filter (peak d P)
  obtain ⟨K,hk,km⟩ := exists_min_image F Finset.card
    ⟨T,mem_filter.mpr ⟨mem_univ _,tp⟩⟩
  have kp := (mem_filter.mp hk).2
  have gp : 0 < gap d T := by
    by_contra! h
    apply bad P hp
    intro X hx
    have g := (tp.2 _ hx).trans h
    unfold gap at g
    omega
  refine ⟨P,T,K,⟨hp,tp,gp,kp,?_,?_,?_,?_⟩,st⟩
  · have g := gp.trans_le (kp.2 _ tp.1)
    unfold gap at g
    exact card_pos.mp (by omega)
  · intro U up
    have pr : peak d P (K ∩ U) := by
      refine ⟨inter_subset_left.trans kp.1,?_⟩
      intro X hx
      have s := supergap d K U
      have g := up.2 _ (union_subset kp.1 up.1)
      have l := kp.2 _ hx
      omega
    have k := km _ (mem_filter.mpr ⟨mem_univ _,pr⟩)
    have e : K ∩ U = K := eq_of_subset_of_card_le inter_subset_left k
    exact (show K ⊆ K ∩ U by rw [e]).trans inter_subset_right
  · intro Q hQ V vp tv
    rw [eq]
    exact mx V (mem_filter.mpr ⟨mem_univ _,Q,hQ,vp,st.trans tv⟩)
  · intro Q hQ V vp tv e
    exact mn V (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Q,hQ,vp,st.trans tv⟩,e.trans eq⟩)
