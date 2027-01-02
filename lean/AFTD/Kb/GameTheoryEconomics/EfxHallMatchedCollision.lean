import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallFreeColumn
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efx_hall_matched_collision

Topic: fair_division   Node: 605fa07fce12

Provenance: helper lemma. OP-7, IN-4063. From steps 91 and 93 and the deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4, arXiv:2612.45371 §3, arXiv:1811.10859 and arXiv:2612.29275. Experiments 103497, 103530 and 103550. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Suppose there are more goods than agents, positive values, and a valid cut of maximum deficiency one with largest maximizing group S. Fix a matching of the outside rows to listed seats outside its neighborhood, leaving p outside that neighborhood unused. There are distinct rows i and j belonging to every group of deficiency one and sharing a highest test seat h, with possibly different tests. A permutation preserving the exterior matching puts i at p, j at h and all rows other than i at listed seats.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n : ℕ} {d : Graph n} {S : Finset (Fin n)} {f z : Fin n → Fin n} {p : Fin n}

def plugged (d : Graph n) (S : Finset (Fin n)) (p : Fin n) (f z : Fin n → Fin n) :=
  Function.Injective z ∧ (∀ i, i ∈ S → z i = p ∨ z i ∈ d i) ∧
    ∀ i, i ∉ S → z i = f i

lemma plugExists (pk : PeakAt d S) (one : gap d S = 1)
    (ph : p ∉ nb d S) (ft : seats d S (nb d S) f) (fp : ∀ i, i ∉ S → f i ≠ p) :
    ∃ z, plugged d S p f z := by
  classical
  let L : Graph n := fun i => if i ∈ S then insert p (d i) else {f i}
  have hall (T : Finset (Fin n)) : T.card ≤ (T.biUnion L).card := by
    have out : (T \ S).image f ⊆ T.biUnion L := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨it,io⟩ := mem_sdiff.mp hi
      exact mem_biUnion.mpr ⟨i,it,by simp [L,io]⟩
    have inj : Set.InjOn f (↑(T \ S) : Set (Fin n)) :=
      ft.1.mono fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have count := card_sdiff_add_card_inter T S
    by_cases non : (T ∩ S).Nonempty
    · obtain ⟨a,at'⟩ := non
      have inn : insert p (nb d (T ∩ S)) ⊆ T.biUnion L := by
        refine insert_subset (mem_biUnion.mpr ⟨a,(mem_inter.mp at').1,
          by simp [L,(mem_inter.mp at').2]⟩) ?_
        intro j hj
        obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
        obtain ⟨it,is'⟩ := mem_inter.mp hi
        exact mem_biUnion.mpr ⟨i,it,by simp only [L,if_pos is']; exact mem_insert_of_mem ij⟩
      have sub := E3130.mono d (show T ∩ S ⊆ S from inter_subset_right)
      have dis : Disjoint ((T \ S).image f) (insert p (nb d (T ∩ S))) := by
        refine disjoint_left.mpr ?_
        intro j hj hm
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have io := (mem_sdiff.mp hi).2
        exact (mem_sdiff.mp (ft.2 _ io)).2 (sub ((mem_insert.mp hm).resolve_left (fp i io)))
      have le := card_le_card (union_subset out inn)
      rw [card_union_of_disjoint dis,card_image_of_injOn inj,
        card_insert_of_notMem (fun h => ph (sub h))] at le
      have bd := (pk.1 (T ∩ S)).trans one.le
      unfold gap at bd
      omega
    have le := card_le_card out
    rw [card_image_of_injOn inj] at le
    rw [not_nonempty_iff_eq_empty.mp non,card_empty] at count
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hall
  exact ⟨g,inj,fun i hi => by simpa [L,hi] using ok i,
    fun i hi => by simpa [L,hi] using ok i⟩

lemma plugCore (ft : seats d S (nb d S) f) (fit : plugged d S p f z)
    {i : Fin n} (ip : z i = p) :
    (∀ k, k ≠ i → z k ∈ d k) ∧ ∀ T, gap d T = 1 → i ∈ T := by
  have paid (k) (ki : k ≠ i) : z k ∈ d k := by
    by_cases ks : k ∈ S
    · exact (fit.2.1 k ks).resolve_left (fun eq => ki (fit.1 (eq.trans ip.symm)))
    rw [fit.2.2 k ks]
    exact (mem_sdiff.mp (ft.2 _ ks)).1
  refine ⟨paid,fun T gt => ?_⟩
  by_contra miss
  have sub : T.image z ⊆ nb d T := by
    intro j hj
    obtain ⟨k,km,rfl⟩ := mem_image.mp hj
    exact incl km (paid k (fun e => miss (e ▸ km)))
  have le := card_le_card sub
  rw [card_image_of_injective _ fit.1] at le
  unfold gap at gt
  omega
end EfxDeficit

theorem efx_hall_matched_collision {n m : ℕ} (hm : n < m) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) {X : Cut n m} (v : valid X) {S : Finset (Fin n)}
    (pk : PeakAt (lists u X) S) (one : gap (lists u X) S = 1)
    {p : Fin n} {f : Fin n → Fin n} (ph : p ∉ nb (lists u X) S)
    (ft : seats (lists u X) S (nb (lists u X) S) f) (fp : ∀ i, i ∉ S → f i ≠ p) :
    ∃ i j h A B, ∃ z : Fin n → Fin n, i ≠ j ∧
      (∀ T, gap (lists u X) T = 1 → i ∈ T ∧ j ∈ T) ∧
      test X h A ∧ pays u X i A ∧ test X h B ∧ pays u X j B ∧
      Function.Injective z ∧ z i = p ∧ z j = h ∧
      (∀ k, k ≠ i → z k ∈ lists u X k) ∧ ∀ k, k ∉ S → z k = f k := by
  classical
  choose t A bt hi using EfxDeficit.top u v hm
  have good (i) : t i ∈ lists u X i := hit (fun a b => (hu a b).le) (bt i) (hi i)
  let D := univ.filter (plugged (lists u X) S p f)
  let agree (z : Fin n → Fin n) := univ.filter fun i => z i = t i
  obtain ⟨g,hg⟩ := plugExists pk one ph ft fp
  obtain ⟨z,hz,mx⟩ := D.exists_max_image (fun y => (agree y).card)
    ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  have fit : plugged (lists u X) S p f z := (mem_filter.mp hz).2
  have onto := Finite.surjective_of_injective fit.1
  obtain ⟨i,ip⟩ := onto p
  obtain ⟨paid,ci⟩ := plugCore ft fit ip
  have is' := ci S one
  have th : t i ∈ nb (lists u X) S := incl is' (good i)
  obtain ⟨j,jh⟩ := onto (t i)
  have ij : i ≠ j := by
    intro e
    exact ph ((ip.symm.trans ((congrArg z e).trans jh)).symm ▸ th)
  have js : j ∈ S := by
    by_contra out
    have eq : f j = t i := (fit.2.2 _ out).symm.trans jh
    exact (mem_sdiff.mp (ft.2 _ out)).2 (eq.symm ▸ th)
  let y := z ∘ Equiv.swap i j
  have yi : y i = t i := by simp [y,jh]
  have yj : y j = p := by simp [y,ip]
  have rest (k) (ki : k ≠ i) (kj : k ≠ j) : y k = z k := by
    simp only [y,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ki kj]
  have fit' : plugged (lists u X) S p f y := by
    refine ⟨fit.1.comp (Equiv.swap i j).injective,?_,?_⟩
    · intro k ks
      by_cases ki : k = i
      · subst k;exact Or.inr (by rw [yi]; exact good _)
      by_cases kj : k = j
      · subst k;exact Or.inl yj
      rw [rest _ ki kj]
      exact fit.2.1 _ ks
    intro k ko
    rw [rest k (by rintro rfl; exact ko is') (by rintro rfl; exact ko js)]
    exact fit.2.2 _ ko
  have cj := (plugCore ft fit' yj).2
  have win : z j = t j := by
    by_contra lose
    have absent : i ∉ agree z := by
      intro mem
      have eq : z i = t i := (mem_filter.mp mem).2
      exact ph ((eq.symm.trans ip) ▸ th)
    have sub : insert i (agree z) ⊆ agree y := by
      refine insert_subset (mem_filter.mpr ⟨mem_univ _,yi⟩) ?_
      intro k km
      have ki : k ≠ i := by rintro rfl; exact absent km
      have kj : k ≠ j := by rintro rfl; exact lose (mem_filter.mp km).2
      exact mem_filter.mpr ⟨mem_univ _,(rest _ ki kj).trans (mem_filter.mp km).2⟩
    have lt := (card_le_card sub).trans (mx y (mem_filter.mpr ⟨mem_univ _,fit'⟩))
    rw [card_insert_of_notMem absent] at lt
    omega
  refine ⟨i,j,t i,A i,A j,z,ij,fun T h => ⟨ci T h,cj T h⟩,bt i,hi i,?_,hi j,
    fit.1,ip,jh,paid,fit.2.2⟩
  rw [jh.symm.trans win]
  exact bt j
