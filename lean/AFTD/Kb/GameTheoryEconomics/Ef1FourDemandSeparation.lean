import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights

/-!
# ef1_four_demand_separation

Topic: fair_division   Node: 9c1989622824

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The source gives the three-agent case. Parity step toward ef1_four_two_covered_seats and ef1_four_vacancy_second_round for three independent observers on four slots.

Let L and V be translation-equivariant four-colorings of partial assignments of n+7 items. At a five-hole board test two colors p,q by choosing a pair of destinations on each hole and summing over all placements and erasure orders. Count orders where the L colors at ranks 0 through 3 are all different and the V colors at ranks 3,4 together with p,q are all different. Two colors are linked if this count is even for every choice of pairs. On some six-hole board with a nonzero coefficient completion and a filled zero, either one of its five-hole refinements has two linked pairs with no link between them, or every distinct pair can be separated by some five-hole refinement. The refinement and product may depend on the pair.
-/

namespace EfDemand
open EfTests EfCycle EfBox EfParent EfSharedFaces EfAlt Finset
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
variable {n : ℕ}

/-- Mixed difference of the edge evaluations on all facets, before the
color on a five-hole board has been chosen. -/
def test (L V : B n → Col) (F C : Pos n) (T : Keys n) (p q : Col) : Bit :=
  cube T (fun A => ∑ e ∈ T, step4 L V A (T.erase e) p q) F C

def pairSum (L : B n → Col) (F : Pos n) (T : Keys n) : Bit :=
  ∑ a, ∑ b, if {b,a} = T then
    hit (color L F ∅) (color L F {a}) (color L F {b,a}) else 0

lemma symCancel {α : Type} [Fintype α] (h : α → α → Bit)
    (hs : ∀ i j, h i j = h j i) (hz : ∀ i, h i i = 0) :
    (∑ i, ∑ j, h i j) = 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  apply sum_involution (fun ij _ => Prod.swap ij)
  · intro ij _
    simp only [Prod.snd_swap,Prod.fst_swap]
    rw [hs ij.1 ij.2,twice]
  · rintro ⟨i,j⟩ _ ne h
    have e : j = i := congrArg Prod.fst h
    subst j
    exact ne (hz i)
  · intros
    exact mem_univ _
  · intros
    rfl

lemma low_faces (L : B n → Col) (F : Pos n) (T : Keys n) (hT : T.card = 3) :
    low L F T =
      (∑ a, ∑ b, ∑ c, if {c,b,a} = T then
        hit (color L F {a}) (color L F {b,a}) (color L F {c,b,a}) else 0)
      + ∑ i ∈ T, pairSum L F (T.erase i) := by
  have left : (∑ a, ∑ b, ∑ c, if {c,b,a} = T then
      hit (color L F ∅) (color L F {b,a}) (color L F {c,b,a}) else 0) = 0 := by
    apply symCancel
    · intros i j
      simp only [show ({i,j} : Keys n) = {j,i} from pair_comm _ _]
    · intro a
      apply sum_eq_zero
      intro c _
      have ne : ({c,a,a} : Keys n) ≠ T := by
        rw [insert_eq_of_mem (mem_singleton_self a)]
        intro e
        have k : ({c,a} : Keys n).card ≤ 2 := card_le_two
        rw [e,hT] at k
        omega
      rw [if_neg ne]
  have mid : (∑ a, ∑ b, ∑ c, if {c,b,a} = T then
      hit (color L F ∅) (color L F {a}) (color L F {c,b,a}) else 0) = 0 := by
    apply sum_eq_zero
    intro a _
    apply symCancel
    · intros i j
      rw [insert_comm]
    · intro b
      have ne : ({b,b,a} : Keys n) ≠ T := by
        rw [insert_idem]
        intro e
        have k : ({b,a} : Keys n).card ≤ 2 := card_le_two
        rw [e,hT] at k
        omega
      rw [if_neg ne]
  have last : (∑ i ∈ T, pairSum L F (T.erase i)) =
      ∑ a, ∑ b, ∑ c, if {c,b,a} = T then
        hit (color L F ∅) (color L F {a}) (color L F {b,a}) else 0 := by
    unfold pairSum
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    exact peel T {b,a} (by rw [hT]; exact Nat.lt_succ_of_le card_le_two)
      (fun _ _ => hit (color L F ∅) (color L F {a}) (color L F {b,a}))
  rw [last]
  have distribute (p : Prop) [Decidable p] (x y : Bit) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by split <;> simp
  simp only [low,lowerStep,R,full_faces,distribute,sum_add_distrib,color] at *
  rw [left,mid,add_zero,add_zero]

lemma cube_drop (h : Pos n → Bit) (F C : Pos n) (T : Keys n) (i : Item n)
    (hi : i ∈ T) (indep : ∀ A x, h (Function.update A i x) = h A) :
    cube T h F C = 0 := by
  rw [splitCube T i hi]
  have e : cube (T.erase i) h (Function.update F i (C i)) C =
      cube (T.erase i) h F C := by
    apply sum_congr rfl
    intro S hs
    have no : i ∉ S := fun z => notMem_erase i T (mem_powerset.mp hs z)
    have eq : patch (Function.update F i (C i)) C S =
        Function.update (patch F C S) i (C i) := by
      funext j
      by_cases a : j = i
      · subst j; simp [patch,no]
      simp [patch,a]
    rw [eq,indep]
  rw [e,twice]

lemma low_mixed (L : B n → Col) (F C : Pos n) (T : Keys n) (hT : T.card = 3) :
    cube T (fun A => low L A T) F C =
      cube T (fun A => ∑ i ∈ T, pairSum L A (T.erase i)) F C := by
  simp only [cube,low_faces L _ T hT,sum_add_distrib]
  suffices eq : (∑ R ∈ T.powerset, ∑ a, ∑ b, ∑ c, if {c,b,a} = T then
      hit (color L (patch F C R) {a}) (color L (patch F C R) {b,a})
        (color L (patch F C R) {c,b,a}) else 0) = 0 by rw [eq,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  by_cases e : ({c,b,a} : Keys n) = T
  · simp only [if_pos e]
    apply cube_drop (fun A => hit (color L A {a}) (color L A {b,a}) (color L A {c,b,a}))
      F C T a (by rw [← e]; simp)
    intros A x
    simp only [color,mark_update A a _ (by simp : a ∈ ({a} : Keys n)),
      mark_update A a _ (by simp : a ∈ ({b,a} : Keys n)),
      mark_update A a _ (by simp : a ∈ ({c,b,a} : Keys n))]
  simp only [if_neg e,sum_const_zero]

lemma closed (L : B n → Col) (F C : Pos n) (T : Keys n) (hT : T.card = 4) :
    cube T (fun A => ∑ i ∈ T, low L A (T.erase i)) F C = 0 := by
  have eq (A : Pos n) := twice_erase T (pairSum L A)
  calc
    _ = cube T (fun A => ∑ i ∈ T, ∑ j ∈ T.erase i, pairSum L A ((T.erase i).erase j)) F C := by
      unfold cube
      rw [sum_comm,sum_comm (s := T.powerset) (t := T)]
      refine sum_congr rfl fun i hi => ?_
      have k : (T.erase i).card = 3 := by rw [card_erase_of_mem hi,hT]
      change cube T (fun A => low L A (T.erase i)) F C =
        cube T (fun A => ∑ j ∈ T.erase i, pairSum L A ((T.erase i).erase j)) F C
      rw [splitCube T i hi,splitCube T i hi (fun A => ∑ j ∈ T.erase i,
        pairSum L A ((T.erase i).erase j)),low_mixed L F C _ k,low_mixed L _ C _ k]
    _ = 0 := by simp only [cube,eq,sum_const_zero]


lemma triangle_sum (L V : B n → Col) (F C : Pos n) (T : Keys n) (hT : T.card = 5)
    (p q r : Col) :
    test L V F C T p q + test L V F C T p r + test L V F C T q r = 0 := by
  have add (i j : Col) :
      full i j p q + full i j p r + full i j q r = full i p q r + full j p q r := by
    have b : ∀ a b c d e : Col,
        full a b c d + full a b c e + full a b d e = full a c d e + full b c d e := by
      decide +kernel
    exact b i j p q r
  let term (A : Pos n) (S : Keys n) := low L A S * full (color V A S) p q r
  let extra (A : Pos n) (S : Keys n) :=
    (∑ i ∈ S, low L A (S.erase i)) * full (color V A S) p q r
  have tri (A : Pos n) (S : Keys n) :
      step4 L V A S p q + step4 L V A S p r + step4 L V A S q r =
        (∑ i ∈ S, term A (S.erase i)) + extra A S := by
    simp only [step4,extra,term,sum_mul,← sum_add_distrib,← mul_add,add]
  have e (A : Pos n) := twice_erase T (term A)
  have ext (S : Keys n) (hs : S.card = 4) (A : Pos n) :
      cube S (fun X => extra X S) A C = 0 := by
    calc
      _ = cube S (fun X => ∑ j ∈ S, low L X (S.erase j)) A C *
            full (color V A S) p q r := by
        rw [cube,cube,sum_mul]
        refine sum_congr rfl fun R hr => ?_
        unfold extra color
        rw [same _ _ _ _ (mem_powerset.mp hr)]
      _ = 0 := by rw [closed _ _ _ _ hs,zero_mul]
  have final (A : Pos n) :
      (∑ i ∈ T, step4 L V A (T.erase i) p q) +
      (∑ i ∈ T, step4 L V A (T.erase i) p r) +
      (∑ i ∈ T, step4 L V A (T.erase i) q r) =
      ∑ i ∈ T, extra A (T.erase i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    simp only [tri,sum_add_distrib,e,zero_add]
  unfold test cube
  rw [← sum_add_distrib,← sum_add_distrib]
  simp only [final]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have k : (T.erase i).card = 4 := by rw [card_erase_of_mem hi,hT]
  change cube T (fun X => extra X (T.erase i)) F C = 0
  rw [splitCube T i hi,ext _ k,ext _ k,zero_add]

/-- All five-dimensional products on one board fail to distinguish these two colors. -/
def linked (L V : B n → Col) (s : B n) (p q : Col) :=
  ∀ F C : Pos n, ∀ T : Keys n, T.card = 5 → mark F T = s → test L V F C T p q = 0

lemma self (L V : B n → Col) (s : B n) (p : Col) : linked L V s p p := by
  intro A C T _ _
  simp [test,cube,step4,full]

variable {L V : B n → Col} {p q r : Col} {s : B n}

lemma linked.symm (h : linked L V s p q) : linked L V s q p := by
  have k : ∀ i j a b : Col, full i j a b = full i j b a := by decide +kernel
  intro F C T size mark
  simpa only [test,cube,step4,k _ _ q p] using h F C T size mark

lemma linked.trans (h : linked L V s p q) (t : linked L V s q r) : linked L V s p r := by
  intro F C T size eq
  simpa only [h F C T size eq,t F C T size eq,zero_add,add_zero] using
    triangle_sum L V F C T size p q r

lemma translated (l : Paints L) (v : Paints V) (g : Col)
    (F C : Pos n) (T : Keys n) (hT : T.card = 5) (p q : Col) :
    test L V (move g ∘ F) (move g ∘ C) T (move g p) (move g q) =
      test L V F C T p q := by
  have c (A : Pos n) (S : Keys n) (h : S ⊆ T) :
      color V (move g ∘ A) S = move g (color V A S) := by
    rw [color,mark_shift,v g _ (liveMark A ((card_le_card h).trans (by omega)))]
    rfl
  apply sum_congr rfl
  intro R _
  have e : patch (move g ∘ F) (move g ∘ C) R = move g ∘ patch F C R := by
    funext i
    by_cases e : i ∈ R <;> simp [patch,e]
  rw [e]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [c _ _ (erase_subset a T),c _ _ ((erase_subset b _).trans (erase_subset a T)),
    full_map (move g) (perm g).injective]
  simp only [low,step_shift l]

lemma link_shift (l : Paints L) (v : Paints V) (g : Col) (s : B n) (i j : Col) :
    linked L V (shift g s) (move g i) (move g j) ↔ linked L V s i j := by
  have a (t : B n) (x y : Col) (h : linked L V (shift g t) (move g x) (move g y)) :
      linked L V t x y := by
    intro F C T size eq
    rw [← translated l v g F C T size]
    exact h _ _ _ size (by rw [mark_shift,eq])
  refine ⟨a _ _ _,fun h => a _ _ _ ?_⟩
  simpa only [invol,shift_twice] using h

/-- A two-pair partition at a five-hole board. -/
def balanced (L V : B n → Col) (s : B n) :=
  ∃ i j k d, full i j k d ≠ 0 ∧ linked L V s i j ∧ linked L V s k d ∧ ¬ linked L V s i k

def center (L V : B n → Col) (s : B n) (a : Col) :=
  ∀ i j, i ≠ j → linked L V s i j → linked L V s a i

lemma has_center (h : ¬ balanced L V s) : ∃ a, center L V s a := by
  by_cases ex : ∃ i j, i ≠ j ∧ linked L V s i j
  · obtain ⟨i,j,ne,ij⟩ := ex
    refine ⟨i,fun k d kd lk => ?_⟩
    by_contra n
    have ik : i ≠ k := fun e => n (e ▸ self _ _ _ _)
    have id : i ≠ d := fun e => n (e ▸ lk.symm)
    have jk : j ≠ k := fun e => n (e ▸ ij)
    have jd : j ≠ d := fun e => n (ij.trans (e ▸ lk.symm))
    exact h ⟨i,j,k,d,by simp [full,ne,ik,id,jk,jd,kd],ij,lk,n⟩
  exact ⟨0,fun i j ne ij => False.elim (ex ⟨i,j,ne,ij⟩)⟩

/-- Equality of tests on every five-hole face of a terminal board. -/
def together (L V : B n → Col) (t : B n) (i j : Col) :=
  ∀ s, (holes s).card = 5 → Refines s t → linked L V s i j

def target (L V : B n → Col) (t : B n) (i : Col) :=
  ∃ j, i ≠ j ∧ together L V t i j

lemma holes_move (g : Col) (t : B n) : holes (shift g t) = holes t := by
  ext i
  cases e : t i <;> simp [holes,shift,e]

lemma center_move (l : Paints L) (v : Paints V) (g : Col) (s : B n) (i : Col) :
    center L V (shift g s) (move g i) ↔ center L V s i := by
  have a (t : B n) (x : Col) (h : center L V (shift g t) (move g x)) :
      center L V t x := by
    intro j k ne hjk
    exact (link_shift l v g t x j).mp
      (h _ _ (fun e => ne ((perm g).injective e)) ((link_shift l v g t j k).mpr hjk))
  refine ⟨a _ _,fun h => a _ _ ?_⟩
  simpa only [invol,shift_twice] using h

lemma target_move (l : Paints L) (v : Paints V) (g : Col) (s : B n) (i : Col) :
    target L V (shift g s) (move g i) ↔ target L V s i := by
  have a (t : B n) (x : Col) (h : target L V t x) : target L V (shift g t) (move g x) := by
    obtain ⟨y,ne,hy⟩ := h
    refine ⟨move g y,fun e => ne ((perm g).injective e),fun p k rp => ?_⟩
    have sub := rp.shifted g
    rw [shift_twice] at sub
    have z := (link_shift l v g (shift g p) x y).mpr
      (hy _ (by rw [holes_move,k]) sub)
    rwa [shift_twice] at z
  refine ⟨fun h => ?_,a _ _⟩
  simpa only [shift_twice,invol] using a _ _ h

noncomputable def select (W : B n → Col → Prop) (s : B n) :=
  move (refColor s) (leastRel (fun i => W s (move (refColor s) i)))

lemma select_mem (W : B n → Col → Prop) (s : B n) (h : ∃ i, W s i) :
    W s (select W s) := by
  obtain ⟨i,hi⟩ := h
  exact leastRel_mem (fun j => W s (move (refColor s) j))
    ⟨move (refColor s) i,by simpa only [invol] using hi⟩

lemma select_paints {W : B n → Col → Prop}
    (h : ∀ g s i, W (shift g s) (move g i) ↔ W s i) : Paints (select W) := by
  intro g t ht
  have rel : (fun i => W (shift g t) (move (refColor (shift g t)) i)) =
      (fun i => W t (move (refColor t) i)) := by
    funext i
    apply propext
    rw [refPaints g t ht,← EfCycle.compose]
    exact h _ _ _
  unfold select
  rw [rel,refPaints g t ht,EfCycle.compose]

noncomputable def paint (L V : B n → Col) (s : B n) : Col :=
  if (holes s).card = 6 then select (target L V) s
  else if (holes s).card = 5 then select (center L V) s else V s

lemma valid (l : Paints L) (v : Paints V) : Paints (paint L V) := by
  intro g s hs
  unfold paint
  rw [holes_move]
  split
  · exact select_paints (target_move l v) g s hs
  split
  · exact select_paints (center_move l v) g s hs
  exact v g s hs

lemma step_eq (F : Pos n) (T : Keys n) (h : T.card = 4) (a b : Col) :
    step4 L (paint L V) F T a b = step4 L V F T a b := by
  refine sum_congr rfl fun i hi => ?_
  simp only [color,paint,holes_mark,card_erase_of_mem hi,h]
  norm_num

lemma mixed_eq (F C : Pos n) (T : Keys n) (h : T.card = 5) (a : Col) :
    cube T (fun A => step5 L (paint L V) A T a) F C =
    test L V F C T (select (center L V) (mark F T)) a := by
  refine sum_congr rfl fun R hr => ?_
  refine sum_congr rfl fun i hi => ?_
  rw [step_eq _ _ (by rw [card_erase_of_mem hi,h])]
  simp [color,same F C R T (mem_powerset.mp hr),paint,holes_mark,h]

lemma facet (A : Pos n) (T : Keys n) (_h : T.card = 6) (i : Item n) (_hi : i ∈ T) :
    Refines (mark A (T.erase i)) (mark A T) := by
  intro j x e
  by_cases k : j ∈ T
  · simp [mark,k] at e
  simpa only [mark,if_neg k,if_neg (show j ∉ T.erase i from fun hj => k (mem_of_mem_erase hj))] using e

lemma vanishing (F C : Pos n) (T : Keys n) (h : T.card = 6)
    (chosen : target L V (mark F T) p)
    (no : ∀ s, (holes s).card = 5 → Refines s (mark F T) → ¬ balanced L V s) :
    cube T (fun A => ∑ i ∈ T, step5 L (paint L V) A (T.erase i) p) F C = 0 := by
  obtain ⟨q,pq,all⟩ := chosen
  unfold cube
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have k : (T.erase i).card = 5 := by rw [card_erase_of_mem hi,h]
  have zero (A : Pos n) (r : mark A T = mark F T) :
      cube (T.erase i) (fun X => step5 L (paint L V) X (T.erase i) p) A C = 0 := by
    let s := mark A (T.erase i)
    have card : (holes s).card = 5 := by unfold s; rw [holes_mark,k]
    have ref : Refines s (mark F T) := r ▸ facet A T h i hi
    have ok := select_mem (center L V) s (has_center (no _ card ref))
    rw [mixed_eq _ _ _ k]
    exact ok p q pq (all s card ref) A C _ k rfl
  change cube T (fun A => step5 L (paint L V) A (T.erase i) p) F C = 0
  rw [splitCube T i hi,zero F rfl,zero _ (mark_update F i T hi _),zero_add]

end EfDemand

open EfTests EfCycle EfBox EfParent EfSharedFaces EfAlt EfDemand Finset in
theorem ef1_four_demand_separation {n : ℕ} (L V : B n → Col)
    (l : Paints L) (v : Paints V) :
    ∃ t : B n, (holes t).card = 6 ∧ (∃ j, t j = some 0) ∧
      (∃ F, mark F (holes t) = t ∧ coeff F (holes t) ≠ 0) ∧
      ((∃ s, (holes s).card = 5 ∧ Refines s t ∧ balanced L V s) ∨
       ∀ i j, i ≠ j → ∃ s, (holes s).card = 5 ∧ Refines s t ∧ ¬ linked L V s i j) := by
  obtain ⟨t,h,zero,good⟩ := ef1_four_six_axis_parity L (EfDemand.paint L V) l (valid l v)
  let C : Pos n := fun _ => 0
  obtain ⟨F,eq,c,_,nz⟩ := good C
  refine ⟨t,h,zero,⟨F,eq,c⟩,?_⟩
  by_cases b : ∃ s, (holes s).card = 5 ∧ Refines s t ∧ balanced L V s
  · exact .inl b
  right
  intro i j ne
  by_contra! none
  have ex : ∃ p, target L V t p := ⟨i,j,ne,none⟩
  have chosen := select_mem _ t ex
  have z := vanishing (L := L) (V := V) F C (holes t) h (p := select (target L V) t)
    (by rw [eq]; exact chosen) (by rw [eq]; exact fun s hs r g => b ⟨s,hs,r,g⟩)
  apply nz
  refine Eq.trans ?_ z
  refine sum_congr rfl fun R hr => ?_
  have er := same F C R _ (mem_powerset.mp hr)
  have k := toFlag L (EfDemand.paint L V) (patch F C R) (holes t) h
  rw [er,eq] at k
  rw [← k,step6]
  refine sum_congr rfl fun f _ => ?_
  simp only [color,er,eq,EfDemand.paint,h,if_true]
