import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# efx_hall_deficiency_transport

Topic: fair_division   Node: 5843d637269b

Provenance: helper lemma. OP-7, IN-4063. Steps 91 and 93. Uses the maximum deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4 and arXiv:2612.45371 §3. Experiment 103497.

In two square list graphs let S be the largest group of maximum deficiency in the first graph and H its neighborhood. Let a be in H and let every maximum-deficiency group seeing a contain i. The rows in S retain every old edge except possibly to a and i sees a in the second graph. Every nonempty group outside S sees strictly more than its size outside H in the second graph. Then maximum deficiency does not increase, and any group still attaining the old maximum lies in S with all its new neighbors in H.
-/

set_option maxHeartbeats 1200000
open Finset E3130 ReserveOne
namespace EfxDeficit
variable {n : ℕ} {d e : Graph n} {S T : Finset (Fin n)} {z : ℤ}

def PeakAt (d : Graph n) (S : Finset (Fin n)) : Prop :=
  Cap d (gap d S) ∧ ∀ T, gap d T = gap d S → T ⊆ S

lemma largest (d : Graph n) : ∃ S, PeakAt d S := by
  classical
  obtain ⟨U,_,up⟩ := has_peak d univ
  have b : Cap d (gap d U) := fun V => up V (subset_univ _)
  let C := univ.filter fun V => gap d V = gap d U
  obtain ⟨S,hs,top⟩ := C.exists_max_image card ⟨U,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have gs := (mem_filter.mp hs).2
  refine ⟨S,?_⟩
  unfold PeakAt
  rw [gs]
  refine ⟨b,fun T gt => ?_⟩
  have hu := (unionEq b gs gt).1
  have eq : S = S ∪ T := eq_of_subset_of_card_le subset_union_left
    (top _ (mem_filter.mpr ⟨mem_univ _,hu⟩))
  exact (show T ⊆ S ∪ T from subset_union_right).trans eq.ge

lemma common (pk : PeakAt d S) (pos : 0 < gap d S) :
    ∃ K : Finset (Fin n), K.Nonempty ∧ gap d K = gap d S ∧
      ∀ T, gap d T = gap d S → K ⊆ T := by
  classical
  let C := univ.filter fun V => gap d V = gap d S
  obtain ⟨K,hk,bot⟩ := C.exists_min_image card ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have gk := (mem_filter.mp hk).2
  refine ⟨K,card_pos.mp ?_,gk,fun T gt => ?_⟩
  · have : 0 < gap d K := gk.symm ▸ pos
    unfold gap at this
    omega
  have hi := (unionEq pk.1 gk gt).2
  have eq : K ∩ T = K := eq_of_subset_of_card_le inter_subset_left
    (bot _ (mem_filter.mpr ⟨mem_univ _,hi⟩))
  exact eq.ge.trans inter_subset_right

def extra (e : Graph n) (S H : Finset (Fin n)) : Prop :=
  ∀ W : Finset (Fin n), Disjoint W S → W.Nonempty → W.card < (nb e W \ H).card

lemma surplus (pk : PeakAt d S) : extra d S (nb d S) := by
  intro W dis non
  have lt : gap d (W ∪ S) < gap d S := by
    refine lt_of_le_of_ne (pk.1 _) (fun eq => ?_)
    obtain ⟨i,hi⟩ := non
    exact disjoint_left.mp dis hi (pk.2 _ eq (mem_union_left _ hi))
  have u := card_sdiff_add_card_eq_card
    (E3130.mono d (show S ⊆ W ∪ S from subset_union_right))
  rw [nb_union,union_sdiff_right] at u
  unfold gap at lt
  rw [card_union_of_disjoint dis,nb_union] at lt
  omega

lemma interior {a i : Fin n} (pk : PeakAt d S) (first : key d (gap d S) i a)
    (hold : a ∈ e i) (keep : ∀ b ∈ S, ∀ j ∈ d b, j ≠ a → j ∈ e b)
    (ha : a ∈ nb d S) (T : Finset (Fin n)) (ts : T ⊆ S) :
    (T.card : ℤ) ≤ (nb e T ∩ nb d S).card + gap d S := by
  have inside := E3130.mono d ts
  have sub : (nb d T).erase a ⊆ nb e T ∩ nb d S := by
    intro j hj
    obtain ⟨ne,jm⟩ := mem_erase.mp hj
    obtain ⟨b,hb,bj⟩ := mem_biUnion.mp jm
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b,hb,keep b (ts hb) j bj ne⟩,inside jm⟩
  have u := card_le_card sub
  have g := pk.1 T
  by_cases at' : a ∈ nb d T
  · by_cases eq : gap d T = gap d S
    · have sm : nb d T ⊆ nb e T ∩ nb d S := by
        intro j hj
        by_cases ne : j = a
        · subst j
          exact mem_inter.mpr ⟨incl (first T eq at') hold,ha⟩
        exact sub (mem_erase.mpr ⟨ne,hj⟩)
      have := card_le_card sm
      unfold gap at g ⊢
      omega
    rw [card_erase_of_mem at'] at u
    unfold gap at g eq ⊢
    omega
  rw [erase_eq_of_notMem at'] at u
  unfold gap at g ⊢
  omega
end EfxDeficit
open EfxDeficit

theorem efx_hall_deficiency_transport {n : ℕ} {d e : Graph n} {S : Finset (Fin n)}
    {a i : Fin n} (pk : PeakAt d S) (first : key d (gap d S) i a)
    (ha : a ∈ nb d S) (hold : a ∈ e i)
    (keep : ∀ b ∈ S, ∀ j ∈ d b, j ≠ a → j ∈ e b)
    (out : extra e S (nb d S)) :
    Cap e (gap d S) ∧ ∀ T, gap e T = gap d S → T ⊆ S ∧ nb e T ⊆ nb d S := by
  have step (T : Finset (Fin n)) :
      gap e T < gap d S ∨ (gap e T ≤ gap d S ∧ T ⊆ S ∧ nb e T ⊆ nb d S) := by
    have aux := interior pk first hold keep ha
    by_cases sub : T ⊆ S
    · have le := aux T sub
      have k := card_le_card (show nb e T ∩ nb d S ⊆ nb e T from inter_subset_left)
      by_cases q : nb e T ⊆ nb d S
      · exact .inr ⟨by unfold gap at le ⊢; omega,sub,q⟩
      have neq : nb e T ∩ nb d S ≠ nb e T :=
        fun t => q (t.ge.trans inter_subset_right)
      have t := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,neq⟩)
      left; unfold gap at le ⊢; omega
    have o := out (T \ S) sdiff_disjoint (sdiff_nonempty.mpr sub)
    have le := aux (T ∩ S) inter_subset_right
    have sub₁ := E3130.mono e (show T ∩ S ⊆ T from inter_subset_left)
    have sub₂ := E3130.mono e (show T \ S ⊆ T from sdiff_subset)
    have dis : Disjoint (nb e (T ∩ S) ∩ nb d S) (nb e (T \ S) \ nb d S) :=
      disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
    have k := card_le_card (union_subset
      ((show nb e (T ∩ S) ∩ nb d S ⊆ nb e (T ∩ S) from inter_subset_left).trans sub₁)
      (sdiff_subset.trans sub₂ : nb e (T \ S) \ nb d S ⊆ nb e T))
    rw [card_union_of_disjoint dis] at k
    have num := card_sdiff_add_card_inter T S
    left; unfold gap at le ⊢; omega
  exact ⟨fun T => (step T).elim le_of_lt And.left,fun T eq =>
    ((step T).resolve_left (not_lt_of_ge eq.ge)).2⟩
