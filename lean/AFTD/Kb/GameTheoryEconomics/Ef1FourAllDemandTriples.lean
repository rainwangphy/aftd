import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSimultaneousCuts
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourForcedArrivals
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity

/-!
# ef1_four_all_demand_triples

Topic: fair_division   Node: 206790886c21

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Step toward ef1_four_two_covered_seats and ef1_four_vacancy_second_round, with three independent observers on four slots. Cone to a demanded label chosen consistently over all products of a four-hole board.

Give two translation-equivariant four-colorings L and V of partial assignments of n+7 items. At a four-hole board call a label demanded if some product of four pairs has odd lower rainbow contributions with that V label at rank three, summed over its eight facets. At five collect the union of demanded labels across the four-hole refinements. On one six-hole board, for every choice of one endpoint per position, some common product with a nonzero coefficient at the other endpoint realizes every three-element subset inside such a union at one of its twelve facets. The facet can depend on the triple. Only rank three of V is used in this necessary condition.
-/

namespace EfRawCut
open EfTests EfBox EfCycle EfParent EfSharedFaces EfAlt EfDemand EfCutParent Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000
variable {n : ℕ} {L V : B n → Col}

/-- The odd labels after summing the vertex contributions at rank four. -/
def request (L V : B n → Col) (F C : Pos n) (T : Keys n) (p : Col) : Bit :=
  cube T (fun X => ∑ i ∈ T, if color V X (T.erase i) = p
    then low L X (T.erase i) else 0) F C

def asked (L V : B n → Col) (s : B n) (p : Col) :=
  ∃ F C : Pos n, ∃ T : Keys n, T.card = 4 ∧ mark F T = s ∧ request L V F C T p ≠ 0

def nearby (L V : B n → Col) (s : B n) (p : Col) :=
  ∃ u, Refines u s ∧ asked L V u p

lemma asked_shift (l : Paints L) (v : Paints V) (g : Col) (t : B n) (p : Col) :
    asked L V (shift g t) (move g p) ↔ asked L V t p := by
  have f (s : B n) (q : Col) (h : asked L V s q) : asked L V (shift g s) (move g q) := by
    obtain ⟨F,C,T,ht,rfl,ne⟩ := h
    refine ⟨move g ∘ F,move g ∘ C,T,ht,mark_shift _ _ _,?_⟩
    suffices eq : request L V (move g ∘ F) (move g ∘ C) T (move g q) = request L V F C T q by
      rwa [eq]
    refine sum_congr rfl fun R _ => ?_
    have e : patch (move g ∘ F) (move g ∘ C) R = move g ∘ patch F C R := by
      funext j
      by_cases h : j ∈ R <;> simp [patch,h]
    rw [e]
    refine sum_congr rfl fun i hi => ?_
    have live := liveMark (patch F C R) (S := T.erase i) (by rw [card_erase_of_mem hi,ht]; decide)
    have inj : Function.Injective (move g) := (perm g).injective
    simp only [color,mark_shift,v g _ live,inj.eq_iff,low,step_shift l]
    split <;> rename_i h <;> simp only [h,if_true,if_false]
  refine ⟨fun h => ?_,f t p⟩
  simpa only [shift_twice,invol] using f _ _ h

lemma nearby_shift (l : Paints L) (v : Paints V) (g : Col) (t : B n) (p : Col) :
    nearby L V (shift g t) (move g p) ↔ nearby L V t p := by
  have f (s : B n) (q : Col) (h : nearby L V s q) : nearby L V (shift g s) (move g q) := by
    obtain ⟨u,r,h⟩ := h
    exact ⟨_,r.shifted g,(asked_shift l v g u q).mpr h⟩
  refine ⟨fun h => ?_,f t p⟩
  simpa only [shift_twice,invol] using f _ _ h

noncomputable def cone (L V : B n → Col) (s : B n) : Col :=
  if (holes s).card = 4 then EfDemand.select (asked L V) s else V s

lemma valid (l : Paints L) (v : Paints V) : Paints (cone L V) := by
  intro g t ht
  unfold cone
  rw [holes_move]
  split
  · exact select_paints (asked_shift l v) g t ht
  exact v g t ht

lemma edge (L V : B n → Col) (F C : Pos n) (T : Keys n) (ht : T.card = 4)
    (p q : Col) :
    cube T (fun A => step4 L (cone L V) A T p q) F C =
      ∑ i, request L V F C T i * full i (EfDemand.select (asked L V) (mark F T)) p q := by
  simp only [request,cube,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset Col))]
  refine sum_congr rfl fun R hr => ?_
  rw [sum_comm (s := (univ : Finset Col))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq]
  simp [color,cone,same F C R T (mem_powerset.mp hr),holes_mark,card_erase_of_mem hj,ht]

lemma pair (L V : B n → Col) {F C : Pos n} {T : Keys n} (ht : T.card = 5)
    {p q : Col} (nz : test L (cone L V) F C T p q ≠ 0) :
    ∃ i j, full i j p q ≠ 0 ∧ nearby L V (mark F T) i ∧ nearby L V (mark F T) j := by
  rw [EfDemand.test,cube,sum_comm] at nz
  obtain ⟨k,hk,bad⟩ := exists_ne_zero_of_sum_ne_zero nz
  have u : (T.erase k).card = 4 := by rw [card_erase_of_mem hk,ht]
  change cube T (fun A => step4 L (cone L V) A (T.erase k) p q) F C ≠ 0 at bad
  rw [splitCube _ _ hk] at bad
  have ex : ∃ A : Pos n, mark A T = mark F T ∧
      cube (T.erase k) (fun X => step4 L (cone L V) X (T.erase k) p q) A C ≠ 0 := by
    by_cases a : cube (T.erase k) (fun X => step4 L (cone L V) X (T.erase k) p q) F C = 0
    · rw [a,zero_add] at bad
      exact ⟨_,mark_update F k T hk _,bad⟩
    exact ⟨F,rfl,a⟩
  obtain ⟨A,eq,ne⟩ := ex
  rw [edge L V _ _ _ u] at ne
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨r,f⟩ := mul_ne_zero_iff.mp nz
  have here : asked L V (mark A (T.erase k)) i := ⟨A,C,_,u,rfl,r⟩
  have ref : Refines (mark A (T.erase k)) (mark F T) := by
    rw [← eq]
    simpa only [Finset.insert_erase hk] using mark_refines A (T.erase k) k
  exact ⟨i,_,f,⟨_,ref,here⟩,_,ref,select_mem _ _ ⟨i,here⟩⟩

end EfRawCut

open EfTests EfBox EfCycle EfParent EfCutParent EfRawCut EfAlt EfSharedFaces EfDemand in
theorem ef1_four_all_demand_triples {n : ℕ} (L V : B n → Col) (l : Paints L) (v : Paints V) :
    ∃ t : B n, (holes t).card = 6 ∧ (∃ j, t j = some 0) ∧
      ∀ C : Pos n, ∃ F : Pos n, mark F (holes t) = t ∧ coeff F (holes t) ≠ 0 ∧
        (∀ i ∈ holes t, F i ≠ C i) ∧ ∀ q, ∃ i ∈ holes t, ∃ A : Pos n,
        (A = F ∨ A = Function.update F i (C i)) ∧
        ∀ j, j ≠ q → nearby L V (mark A ((holes t).erase i)) j := by
  let W := EfDemand.select (nearby L V)
  obtain ⟨t,ht,e,good⟩ := ef1_four_simultaneous_cuts L (cone L V) W l
    (EfRawCut.valid l v) (select_paints (nearby_shift l v))
  refine ⟨t,ht,e,fun C => ?_⟩
  obtain ⟨F,eq,c,ne,k⟩ := good C
  refine ⟨F,eq,c,ne,fun q => ?_⟩
  obtain ⟨i,hi,A,a,_,nz⟩ := EfCutShadow.someFacet _ _ _ _ _ _ _ (k q)
  let s := mark A ((holes t).erase i)
  obtain ⟨x,y,f,hx,hy⟩ := EfRawCut.pair L V (by rw [Finset.card_erase_of_mem hi,ht]) nz
  have hw : nearby L V s (W s) := select_mem _ _ ⟨x,hx⟩
  have four : ∀ a b c d j : Col, full a b c d ≠ 0 → j ≠ d → j = a ∨ j = b ∨ j = c := by
    decide +kernel
  refine ⟨i,hi,A,a,fun j hj => ?_⟩
  rcases four _ _ _ _ j f hj with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hw
