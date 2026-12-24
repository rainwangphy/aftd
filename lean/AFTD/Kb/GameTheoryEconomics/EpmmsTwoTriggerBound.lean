import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_two_trigger_bound

Topic: fair_division   Node: 55d551d9fca4

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

In the sorted four-agent two-voter test, suppose both voters are trapped, reciprocal prices hold, and b insists against a outside X. Suppose T in Y contains a most expensive good for b and the other reserved goods together are worth at least each unreserved Y item to b. There are at most two additional Y goods J such that voter a accepts X enlarged by T and J and values it strictly above a quarter of the total. Thus the excess above four times X is strictly less than four times the value of these reserved and additional goods together.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
open E3130.Reserve E3130.SortedBins

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {D E F X Y T U V W P Q R : Goods m}

lemma pickFill (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (D S : Goods m) :
    ∃ U J : Goods m, U ⊆ S ∧ J ⊆ U ∧ J.card ≤ 1 ∧
      (takes u a (D ∪ U) ∨ U = S) ∧
      (¬takes u a (D ∪ (U \ J)) ∨ U \ J = ∅) := by
  classical
  by_cases yes : ∃ L ⊆ S, takes u a (D ∪ L)
  · obtain ⟨L,sl,t⟩ := yes
    let A := S.powerset.filter (fun I => takes u a (D ∪ I))
    have ini : L ∈ A := mem_filter.mpr ⟨mem_powerset.mpr sl,t⟩
    obtain ⟨U,h,lo⟩ := exists_min_image A card ⟨L,ini⟩
    obtain ⟨s,p⟩ := mem_filter.mp h
    by_cases g : U.Nonempty
    · obtain ⟨j,r⟩ := g
      refine ⟨U,{j},mem_powerset.mp s,singleton_subset_iff.mpr r,by simp,.inl p,.inl ?_⟩
      intro k
      have z := lo (U \ {j}) (mem_filter.mpr
        ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp s)),k⟩)
      exact (card_lt_card (show U \ {j} ⊂ U from ⟨sdiff_subset,
        fun b => (mem_sdiff.mp (b r)).2 (mem_singleton_self j)⟩)).not_ge z
    refine ⟨U,∅,mem_powerset.mp s,empty_subset _,by simp,.inl p,.inr ?_⟩
    simp [not_nonempty_iff_eq_empty.mp g]
  exact ⟨S,∅,Subset.rfl,empty_subset _,by simp,.inr rfl,.inl (by
      rw [sdiff_empty]; exact fun z => yes ⟨S,Subset.rfl,z⟩)⟩

lemma strictLead (nn : ∀ k g, 0 ≤ u k g) (e : indexed a b c i) (f : four P Q R X)
    (p : takes u a P → worth (u a) P < worth (u a) X)
    (q : takes u a Q → worth (u a) Q < worth (u a) X)
    (r : takes u a R → worth (u a) R < worth (u a) X) :
    takes u a X ∧ worth (u a) univ < 4 * worth (u a) X := by
  have x := fun h k l => p (fourTop nn e a f h k l)
  have y := fun h k l => q (fourTop nn e a f.ab h k l)
  have z := fun h k l => r (fourTop nn e a f.bc.ab h k l)
  have h0 : max (max (worth (u a) P) (worth (u a) Q)) (worth (u a) R) < worth (u a) X := by
    rcases le_total (worth (u a) P) (worth (u a) Q) with d|d
    · rw [max_eq_right d]
      rcases le_total (worth (u a) Q) (worth (u a) R) with g|g
      · rw [max_eq_right g]
        by_contra! l
        exact (z (d.trans g) g l).not_ge l
      rw [max_eq_left g]
      by_contra! l
      exact (y d g l).not_ge l
    rw [max_eq_left d]
    rcases le_total (worth (u a) P) (worth (u a) R) with g|g
    · rw [max_eq_right g]
      by_contra! l
      exact (z g (d.trans g) l).not_ge l
    rw [max_eq_left g]
    by_contra! l
    exact (x d g l).not_ge l
  obtain ⟨j,k⟩ := max_lt_iff.mp h0
  obtain ⟨l,s⟩ := max_lt_iff.mp j
  exact ⟨fourTop nn e a f.cd.bc.ab l.le s.le k.le,by linarith only [fourSum f (u a),l,s,k]⟩
end E3130.Reserve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {D E F X Y T U V W P Q R J K : Goods m}
lemma reassignFill (p : four D E F (X ∪ Y)) (xy : Disjoint X Y)
    (ty : T ⊆ Y) (us : U ⊆ Y \ T) (vs : V ⊆ (Y \ T) \ U)
    (ju : J ⊆ U) (kv : K ⊆ V) :
    four (D ∪ (U \ J)) (E ∪ (V \ K)) (F ∪ (((Y \ T) \ U) \ V)) (X ∪ (T ∪ (J ∪ K))) := by
  intro z
  have o := p z
  have a1 : z ∈ T → z ∈ Y := @ty z
  have a2 : z ∈ U → z ∈ Y \ T := @us z
  have a3 : z ∈ V → z ∈ (Y \ T) \ U := @vs z
  have a4 : z ∈ J → z ∈ U := @ju z
  have a5 : z ∈ K → z ∈ V := @kv z
  have a6 : z ∈ X → z ∉ Y := fun w => disjoint_left.mp xy w
  simp only [mem_union,mem_sdiff] at o a2 a3 ⊢
  grind

lemma withoutFill (h : four D E F (X ∪ Y)) (us : U ⊆ Y) : (D ∪ U) \ Y = D := by
  ext z
  have t : z ∈ D → z ∉ Y := fun w => disjoint_left.mp
    (disjoint_union_right.mp h.cd.bc.dj).2 w
  have j : z ∈ U → z ∈ Y := @us z
  simp only [mem_sdiff,mem_union]
  tauto

lemma twoTrigger (nn : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (xy : Disjoint X Y) (yx : worth (u a) Y ≤ worth (u a) X)
    (ty : T ⊆ Y) (fail : ¬ free u a X Y T) :
    ∃ J : Goods m, J ⊆ Y \ T ∧ J.card ≤ 2 ∧ takes u a (X ∪ (T ∪ J)) ∧
      worth (u a) univ < 4 * worth (u a) (X ∪ (T ∪ J)) := by
  by_contra no
  apply fail
  intro D E F f ld le lf
  obtain ⟨U,J,us,ju,jc,du,dj⟩ := pickFill u a D (Y \ T)
  obtain ⟨V,K,vs,kv,kc,ev,ek⟩ := pickFill u a E ((Y \ T) \ U)
  let W := ((Y \ T) \ U) \ V
  by_cases yes : takes u a (D ∪ U) ∧ takes u a (E ∪ V) ∧ takes u a (F ∪ W)
  · have p := reassignFill f xy ty us vs (empty_subset U) (empty_subset V)
    simp only [sdiff_empty,union_empty] at p
    exact ⟨_,_,_,⟨p,xy.mono_right ty,yes.1,yes.2.1,yes.2.2⟩,
      withoutFill f (us.trans sdiff_subset),
      withoutFill f.ab (vs.trans (sdiff_subset.trans sdiff_subset)),
      withoutFill f.bc.ab (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))⟩
  exfalso
  have fc : ¬ takes u a (F ∪ W) ∨ W = ∅ := by
    by_cases fw : takes u a (F ∪ W)
    · right
      rcases du with hh|hh
      · rcases ev with z|z
        · exact False.elim (yes ⟨hh,z,fw⟩)
        simp [W,z]
      simp [W,hh]
    exact .inl fw
  let L := X ∪ (T ∪ (J ∪ K))
  have lead (C S : Goods m) (sm : worth (u a) C < worth (u a) Y)
      (h : ¬ takes u a (C ∪ S) ∨ S = ∅) :
      takes u a (C ∪ S) → worth (u a) (C ∪ S) < worth (u a) L := by
    intro t
    rw [h.resolve_left (fun n => n t),union_empty]
    exact sm.trans_le (yx.trans (worth_mon _ (nn a) (show X ⊆ L from subset_union_left)))
  obtain ⟨take,ht⟩ := strictLead nn e (reassignFill f xy ty us vs ju kv)
    (lead D _ ld dj) (lead E _ le ek) (lead F _ lf fc)
  exact no ⟨J ∪ K,union_subset (ju.trans us) (kv.trans (vs.trans sdiff_subset)),
    (card_union_le _ _).trans (by omega),take,ht⟩
end E3130.Reserve

theorem epmms_two_trigger_bound {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (T : Goods m) (g : Fin m) (top : Guard (u b) Y T g) :
    ∃ J : Goods m, J ⊆ Y \ T ∧ J.card ≤ 2 ∧ takes u a (X ∪ (T ∪ J)) ∧
      excess (u a) X < 4 * worth (u a) (T ∪ J) := by
  obtain ⟨_,_,_,_,_,_,dj,yx,_⟩ := together hu e o ta tb ab
  obtain ⟨J,s,k,t,l⟩ := twoTrigger hu e dj yx top.sub
    (epmms_two_reserve_obstruction u hu a b c i e X Y o ta tb ab ba h T g top)
  rw [worth_add _ (dj.mono_right (union_subset top.sub (s.trans sdiff_subset)))] at l
  exact ⟨J,s,k,t,by unfold excess; linarith only [l]⟩
