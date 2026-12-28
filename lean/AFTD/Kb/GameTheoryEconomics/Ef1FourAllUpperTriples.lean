import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_all_upper_triples

Topic: fair_division   Node: 95de6fedde21

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Equivariant upper labels in the AFTD parity method, strengthening ef1_four_two_erasure_flags. Experiments 87214 and 87222 separate unrelated label changes from nested ones.

For any natural number n and any two equivariant colorings L and U of partial assignments of n+7 items to four slots (translation of the filled slots by the four-element group translates the color whenever at least one item is assigned), there is one partial assignment P with the following property for every slot color i. There exist six distinct items a,b,c,d,e,f and a complete assignment F such that erasing all six leaves P, the EfCycle coefficient of F for the set of these items is nonzero, the weighted lower parity EfTests.oddLower of L at F in the order a,b,c,d,e,f is nonzero, and the U colors after erasing the first three, first four and first five items together with i are all distinct. The ordered items and F may vary with i. Thus the same six-hole assignment admits upper triples omitting each possible color.
-/

namespace EfUpperTriples
open EfTests EfCycle EfBox Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {n : ℕ} {L U : B n → Col}

lemma shift_fill (g : Col) (F : Pos n) (a b c : Item n) (x y z : Col) :
    fill (move g ∘ F) a b c (move g x) (move g y) (move g z) =
      move g ∘ fill F a b c x y z := by
  funext i
  by_cases ic : i = c
  · subst i
    simp [fill]
  by_cases ib : i = b
  · subst i
    simp [fill,ic]
  by_cases ia : i = a
  · subst i
    simp [fill,ic,ib]
  simp [fill,ic,ib,ia]

lemma shift_odd (l : Paints L) (g : Col) (F : Pos n) (a b c d e f : Item n) :
    oddLower L (move g ∘ F) a b c d e f = oddLower L F a b c d e f := by
  let W (G : Pos n) (x y z : Col) :=
    C G a b c d e f x y z * lower L (fill G a b c x y z) a b c
  let G := move g ∘ F
  change (∑ x, ∑ y, ∑ z, W G x y z) = ∑ x, ∑ y, ∑ z, W F x y z
  rw [← Equiv.sum_comp (perm g) (fun x => ∑ y, ∑ z, W G x y z)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (perm g) (fun y => ∑ z, W G (perm g x) y z)]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (perm g) (W G (perm g x) (perm g y))]
  refine sum_congr rfl fun z _ => ?_
  change W (move g ∘ F) (move g x) (move g y) (move g z) = W F x y z
  simp only [W,C,shift_fill,translate,lower,orders,step_shift l]

/-- One upper triangle above an odd lower sum, with missing color i. -/
def occurs (L U : B n → Col) (P : B n) (i : Col) : Prop :=
  ∃ (a b c d e f : Item n) (F : Pos n),
    ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
    coeff F {f,e,d,c,b,a} ≠ 0 ∧ oddLower L F a b c d e f ≠ 0 ∧
    mark F {f,e,d,c,b,a} = P ∧
    full (U (mark F {c,b,a})) (U (mark F {d,c,b,a})) (U (mark F {e,d,c,b,a})) i = 1

lemma shifted (l : Paints L) (u : Paints U) (g : Col) (P : B n) (i : Col)
    (h : occurs L U P i) : occurs L U (shift g P) (move g i) := by
  obtain ⟨a,b,c,d,e,f,F,hc,nz,odd,rfl,col⟩ := h
  refine ⟨a,b,c,d,e,f,move g ∘ F,hc,?_,?_,mark_shift g F _,?_⟩
  · exact fun eq => nz ((EfCycle.translate g F {f,e,d,c,b,a}).symm.trans eq)
  · exact fun eq => odd ((shift_odd l g F a b c d e f).symm.trans eq)
  rw [mark_shift,mark_shift,mark_shift,
    u g (mark F {c,b,a}) (liveMark F (card_le_three.trans (by decide))),
    u g (mark F {d,c,b,a}) (liveMark F (card_le_four.trans (by decide))),
    u g (mark F {e,d,c,b,a}) (liveMark F (card_le_five.trans (by decide))),
    full_map (move g) (perm g).injective]
  exact col

lemma shifted_iff (l : Paints L) (u : Paints U) (g : Col) (P : B n) (i : Col) :
    occurs L U (shift g P) (move g i) ↔ occurs L U P i := by
  refine ⟨fun h => ?_,shifted l u g P i⟩
  have cancel : shift g (shift g P) = P := by
    funext j
    change ((P j).map (move g)).map (move g) = P j
    cases P j <;> simp [invol]
  simpa only [cancel,invol] using shifted l u g _ _ h

def holes (P : B n) := univ.filter (fun j => P j = none)

lemma holes_shift (g : Col) (P : B n) : holes (shift g P) = holes P := by
  ext i
  cases e : P i <;> simp [holes,shift,e]

lemma holes_mark (F : Pos n) (s : Finset (Item n)) : holes (mark F s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [holes,mark,h]

noncomputable def leastRel (T : Col → Prop) : Col := by
  classical
  exact if h : (univ.filter T).Nonempty then (univ.filter T).min' h else 0

lemma leastRel_mem (T : Col → Prop) (h : ∃ i, T i) : T (leastRel T) := by
  classical
  obtain ⟨i,hi⟩ := h
  have ex : (univ.filter T).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  rw [leastRel,dif_pos ex]
  exact (mem_filter.mp (min'_mem _ ex)).2

noncomputable def fixLast (L U : B n → Col) (P : B n) : Col :=
  if (holes P).card = 6 then
    move (refColor P) (leastRel (fun i => ¬ occurs L U P (move (refColor P) i)))
  else U P

lemma fixed_paints (l : Paints L) (u : Paints U) : Paints (fixLast L U) := by
  intro g P hp
  have rel : (fun i => ¬ occurs L U (shift g P) (move (refColor (shift g P)) i)) =
      (fun i => ¬ occurs L U P (move (refColor P) i)) := by
    funext i
    apply propext
    rw [refPaints g P hp,← EfCycle.compose,shifted_iff l u]
  unfold fixLast
  rw [holes_shift]
  split
  · rw [rel,refPaints g P hp,EfCycle.compose]
  exact u g P hp

lemma fixed_small (L U : B n → Col) (F : Pos n) (s : Finset (Item n))
    (small : s.card < 6) : fixLast L U (mark F s) = U (mark F s) := by
  rw [fixLast,holes_mark,if_neg small.ne]

end EfUpperTriples

open EfTests EfCycle EfBox EfUpperTriples in
theorem ef1_four_all_upper_triples {n : ℕ} (L U : B n → Col)
    (l : Paints L) (u : Paints U) : ∃ P : B n, ∀ i : Col, occurs L U P i := by
  obtain ⟨a,b,c,d,e,f,F,card,nz,up,odd⟩ := EfTests.simultaneous l (fixed_paints l u)
  let P := mark F {f,e,d,c,b,a}
  have hp : (holes P).card = 6 := by simpa only [P,holes_mark] using card
  have ex : occurs L U P (fixLast L U P) := by
    refine ⟨a,b,c,d,e,f,F,card,nz,odd,rfl,?_⟩
    unfold upper R at up
    rw [fixed_small L U F {c,b,a} (lt_of_le_of_lt Finset.card_le_three (by decide)),
        fixed_small L U F {d,c,b,a} (lt_of_le_of_lt Finset.card_le_four (by decide)),
        fixed_small L U F {e,d,c,b,a} (lt_of_le_of_lt Finset.card_le_five (by decide))] at up
    exact up
  refine ⟨P,fun i => ?_⟩
  by_contra h
  have bad : ∃ j, ¬ occurs L U P (move (refColor P) j) :=
    ⟨move (refColor P) i,by simpa only [invol] using h⟩
  rw [fixLast,if_pos hp] at ex
  exact leastRel_mem _ bad ex
