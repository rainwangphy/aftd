import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightStep
import AFTD.Kb.GameTheoryEconomics.Ef1FourAllDemandTriples
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest

/-!
# ef1_four_spare_forks

Topic: fair_division   Node: b4a342236fad

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. Use ef1_four_all_demand_triples with a shared equivariant choice of a light spare.

With at least 28 items and three strict bundle orders there is a partial assignment to four nonempty bases leaving six items. For each omitted label one can commit an item leaving every other label j possible as a spare. For each such j there is a further one-item commitment from which two distinct one-item commitments give light completions, one with j spare and one with a different spare. The spare gets at most one of the last three items, the spare and each other slot together get at most two and every EF1 comparison needs at most one deletion among the last three items.
-/

namespace EfLightLink
open EfBox EfTests EfCycle EfParent EfCover EfSharedFaces EfAlt EfRawCut EfLightBoard Finset
open EfPaint (part translatePart)
open EfVacant (TripleProfile)
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
variable {n : ℕ} {v : TripleProfile (n+7)} {r p : B n} {s : Col}

lemma translated (g : Col) (h : Light v p s) : Light v (shift g p) (move g s) := by
  obtain ⟨G,r,seat,c,d⟩ := h
  have inj : Function.Injective (move g) := (perm g).injective
  refine ⟨move g ∘ G,move g ∘ r,⟨?_,inj.comp seat.inj,fun i => inj.ne (seat.vacant i),?_⟩,?_,?_⟩
  · intro x
    rcases seat.fits x with hx|hx <;> simp [shift,hx]
  · intro i j
    obtain ⟨t,ht⟩ := (perm g).surjective j
    change move g t = j at ht
    rw [← ht]
    simp only [whole,Function.comp_apply,mark_shift,translatePart]
    rcases seat.ok i t with a|⟨x,hx,hp,a⟩
    · exact Or.inl a
    exact Or.inr ⟨x,hx,by simp [shift,hp],a⟩
  · simpa only [whole,mark_shift,translatePart] using c
  intro j
  obtain ⟨t,ht⟩ := (perm g).surjective j
  change move g t = j at ht
  rw [← ht]
  simpa only [whole,mark_shift,translatePart] using d t

lemma valid (v : TripleProfile (n+7)) : Paints (EfDemand.select (Light v)) := by
  apply EfDemand.select_paints
  intro g t i
  refine ⟨fun h => ?_,translated _⟩
  simpa only [shift_twice,invol] using translated g h

lemma grows (h : Refines r p) (a : Col) : part p a ⊆ part r a := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h x _ (mem_filter.mp hx).2⟩

lemma twoRequests {L V : B n → Col} {F C : Pos n} {T : Keys n}
    (ht : T.card = 4) (nz : request L V F C T s ≠ 0) :
    ∃ j, j ≠ s ∧ request L V F C T j ≠ 0 := by
  have total : ∑ j, request L V F C T j = 0 := by
    unfold request cube
    rw [sum_comm]
    have eq := EfDemand.closed L F C T ht
    unfold cube at eq
    refine Eq.trans ?_ eq
    apply sum_congr rfl
    intro A _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  by_contra h
  push Not at h
  rw [sum_eq_single s (fun j _ ne => h j ne) (fun a => (a (mem_univ _)).elim)] at total
  exact nz total

def Child (v : TripleProfile (n+7)) (u r : B n) (j : Col) :=
  Refines r u ∧ (holes r).card = 3 ∧ Light v r j ∧ EfDemand.select (Light v) r = j

def Fork (v : TripleProfile (n+7)) (p : B n) (j : Col) :=
  ∃ u, Refines u p ∧ (holes u).card = 4 ∧
    ∃ r r' k, j ≠ k ∧ r ≠ r' ∧ Child v u r j ∧ Child v u r' k

lemma present (hi : ∀ i, Function.Injective (v i)) {F C : Pos n} {T : Keys n}
    (ht : T.card = 4) (core : ∀ a, (part (mark F T) a).Nonempty)
    (nz : request (activeColor v) (EfDemand.select (Light v)) F C T s ≠ 0) :
    ∃ r, Child v (mark F T) r s := by
  unfold request cube at nz
  obtain ⟨R,hR,h⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨i,hi',e⟩ := exists_ne_zero_of_sum_ne_zero h
  split at e
  · rename_i seat
    let A := patch F C R
    have ref : Refines (mark A (T.erase i)) (mark F T) := by
      rw [← same F C R T (mem_powerset.mp hR)]
      simpa only [insert_erase hi'] using mark_refines A (T.erase i) i
    have k : (T.erase i).card = 3 := by rw [card_erase_of_mem hi',ht]
    refine ⟨_,ref,by rw [holes_mark,k],?_,seat⟩
    rw [← seat]
    apply EfDemand.select_mem
    have rich (a : Col) := (core a).mono (grows ref a)
    unfold low at e
    obtain ⟨a,_,e⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨b,_,e⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨c,_,e⟩ := exists_ne_zero_of_sum_ne_zero e
    split at e
    · rename_i tk
      change ∃ t, Light v (mark A (T.erase i)) t
      rw [← tk]
      rw [← tk] at k rich
      exact ef1_four_light_step v hi A a b c k rich e
    exact (e rfl).elim
  exact (e rfl).elim

lemma build (hi : ∀ i, Function.Injective (v i)) (core : ∀ a, (part p a).Nonempty)
    (h : nearby (activeColor v) (EfDemand.select (Light v)) p s) : Fork v p s := by
  obtain ⟨u,ref,F,C,T,ht,rfl,nz⟩ := h
  have rich (a : Col) := (core a).mono (grows ref a)
  obtain ⟨j,ne,other⟩ := twoRequests ht nz
  obtain ⟨r,e⟩ := present hi ht rich nz
  obtain ⟨r',e'⟩ := present hi ht rich other
  refine ⟨_,ref,by rw [holes_mark,ht],_,_,_,ne.symm,?_,e,e'⟩
  rintro rfl
  exact ne (e'.2.2.2.symm.trans e.2.2.2)

end EfLightLink

open EfTests EfBox EfCycle EfParent EfAlt EfLightLink EfLightBoard in
open EfVacant (TripleProfile) in
theorem ef1_four_spare_forks {n : ℕ} (size : 28 ≤ n+7) (v : TripleProfile (n+7))
    (hi : ∀ i, Function.Injective (v i)) :
    ∃ t : B n, (holes t).card = 6 ∧ (∀ j, (EfPaint.part t j).Nonempty) ∧
      ∀ q : Col, ∃ p, Refines p t ∧ (holes p).card = 5 ∧ ∀ j, j ≠ q → Fork v p j := by
  obtain ⟨t,ht,_,g⟩ := ef1_four_all_demand_triples (activeColor v) (EfDemand.select (Light v))
    (activePaints v) (EfLightLink.valid v)
  obtain ⟨F,eq,nz,_,h⟩ := g (fun _ => 0)
  have core (j : Col) : (EfPaint.part t j).Nonempty := by
    obtain ⟨i,_,out,e⟩ := EfCycle.guard size F _ ht.le nz j
    exact ⟨i,by rw [← eq]; exact (EfPaint.mem _ _ _ _).mpr ⟨out,e⟩⟩
  refine ⟨t,ht,core,?_⟩
  intro q
  obtain ⟨i,hi',A,a,k⟩ := h q
  have same : mark A (holes t) = t := by
    rcases a with rfl|rfl
    · exact eq
    rwa [mark_update _ _ _ hi']
  have ref : Refines (mark A ((holes t).erase i)) t := by
    have s := mark_refines A ((holes t).erase i) i
    rwa [Finset.insert_erase hi',same] at s
  refine ⟨_,ref,?_,fun j ne => EfLightLink.build hi
    (fun b => (core b).mono (grows ref b)) (k j ne)⟩
  rw [holes_mark,Finset.card_erase_of_mem hi',ht]
