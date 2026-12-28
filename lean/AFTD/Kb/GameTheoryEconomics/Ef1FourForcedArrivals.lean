import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSimultaneousCuts
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourSharedChainParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_forced_arrivals

Topic: fair_division   Node: 51456a8e72ae

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Step toward ef1_four_two_covered_seats and ef1_four_vacancy_second_round, with three independent observers on four slots. Track an arbitrary low predicate through ef1_four_simultaneous_cuts.

Give an arbitrary low predicate on bundles and use physical slot labels. Suppose each five-hole board with nonempty cores and a nonzero cut has two distinct low slots and no cut separates two low slots there. With at least 28 positions, on some six-hole board at least three labels are low. For every choice of star centers a single product of six pairs with nonzero endpoint coefficient works simultaneously for each such label q. Some facet gives its new item to q, makes its bundle high, and separates q from the selected low slot on the facet.
-/

namespace EfCutShadow
open EfTests EfBox EfCycle EfParent EfDemand EfCutParent EfSharedFaces Finset
open EfPaint (part)
open EfVacant (Bag)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {n : ℕ} (b : Bag (n+7) → Prop)

def lit (t : B n) (j : Col) : Prop := b (part t j)

noncomputable def pick (s : B n) : Col := EfDemand.select (lit b) s

lemma pick_eq (s : B n) (h : ∃ i, lit b s i) : lit b s (pick b s) :=
  select_mem _ _ h

lemma painted : Paints (pick b) :=
  select_paints (fun g s j => by rw [lit,lit,EfPaint.translatePart])

def two (s : B n) : Prop := ∃ j k, j ≠ k ∧ lit b s j ∧ lit b s k

def three (s : B n) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ lit b s i ∧ lit b s j ∧ lit b s k

def supports (L V : B n → Col) : Prop :=
  ∀ s : B n, (holes s).card = 5 → (∀ j, (part s j).Nonempty) →
    ∀ p q, ¬ linked L V s p q → two b s ∧ ¬ (lit b s p ∧ lit b s q)

def breaks (L V : B n → Col) (F C : Pos n) (T : Keys n) (q : Col) : Prop :=
  ∃ i ∈ T, ∃ A : Pos n, (A = F ∨ A = Function.update F i (C i)) ∧
    physical A i = q ∧ ¬ lit b (mark A (T.erase i)) q ∧
    side L V (pick b) C q A (T.erase i) ≠ 0

lemma keep (A : Pos n) (T : Keys n) (i : Item n) (j : Col) (ne : physical A i ≠ j) :
    part (mark A (T.erase i)) j = part (mark A T) j := by
  ext x
  simp only [EfPaint.mem,mem_erase]
  by_cases e : x = i
  · subst x; simp [ne]
  simp [e]

lemma seen {L V : B n → Col} (h : supports b L V)
    {A C : Pos n} {T : Keys n} {i : Item n} {q : Col}
    (ht : T.card = 6) (hi : i ∈ T)
    (core : ∀ j, (part (mark A T) j).Nonempty)
    (nz : side L V (pick b) C q A (T.erase i) ≠ 0) :
    two b (mark A (T.erase i)) ∧ ¬ lit b (mark A (T.erase i)) q := by
  let s := mark A (T.erase i)
  have k : (T.erase i).card = 5 := by rw [card_erase_of_mem hi,ht]
  have cores : ∀ j, (part s j).Nonempty := by
    intro j
    obtain ⟨x,hx⟩ := core j
    have e := (EfPaint.mem _ _ _ _).mp hx
    exact ⟨x,(EfPaint.mem _ _ _ _).mpr ⟨fun a => e.1 (mem_of_mem_erase a),e.2⟩⟩
  obtain ⟨several,apart⟩ := h s (by unfold s; rw [holes_mark,k]) cores (pick b s) q
    (fun link => nz (link A C _ k rfl))
  refine ⟨several,fun lq => apart ⟨pick_eq b _ ?_,lq⟩⟩
  obtain ⟨j,_,_,hj,_⟩ := several
  exact ⟨j,hj⟩

lemma someFacet (L V W : B n → Col) (F C : Pos n) (T : Keys n) (q : Col)
    (nz : EfCutParent.boundary T F C (side L V W C q) ≠ 0) :
    ∃ i ∈ T, ∃ A : Pos n, (A = F ∨ A = Function.update F i (C i)) ∧
      mark A T = mark F T ∧ side L V W C q A (T.erase i) ≠ 0 := by
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  by_cases e : side L V W C q F (T.erase i) = 0
  · rw [e,zero_add] at ne
    exact ⟨i,hi,_,.inr rfl,mark_update F i T hi _,ne⟩
  exact ⟨i,hi,F,.inl rfl,rfl,e⟩

lemma forced {L V : B n → Col} (h : supports b L V)
    (F C : Pos n) (T : Keys n) (ht : T.card = 6)
    (core : ∀ j, (part (mark F T) j).Nonempty)
    (nz : ∀ q, EfCutParent.boundary T F C (side L V (pick b) C q) ≠ 0) :
    three b (mark F T) ∧ ∀ q, lit b (mark F T) q → breaks b L V F C T q := by
  have ex : ∃ q, lit b (mark F T) q := by
    obtain ⟨i,hi,A,_,eq,s⟩ := someFacet _ _ _ _ _ _ _ (nz 0)
    obtain ⟨⟨j,k,ne,a,c⟩,_⟩ := seen b h ht hi (by rwa [eq]) s
    rw [← eq]
    by_cases e : physical A i = j
    · exact ⟨k,by rwa [lit,← keep A T i k (e.symm ▸ ne)]⟩
    exact ⟨j,by rwa [lit,← keep A T i j e]⟩
  have all (q : Col) (lq : lit b (mark F T) q) :
      three b (mark F T) ∧ breaks b L V F C T q := by
    obtain ⟨i,hi,A,alt,eq,s⟩ := someFacet _ _ _ _ _ _ _ (nz q)
    obtain ⟨⟨j,k,ne,a,c⟩,no⟩ := seen b h ht hi (by rwa [eq]) s
    have atq : physical A i = q := by
      by_contra e
      exact no (by rwa [lit,keep A T i q e,eq])
    have qj : q ≠ j := fun e => no (e ▸ a)
    have qk : q ≠ k := fun e => no (e ▸ c)
    refine ⟨⟨q,j,k,qj,qk,ne,lq,?_,?_⟩,i,hi,A,alt,atq,no,s⟩
    · rwa [lit,← eq,← keep A T i j (atq.symm ▸ qj)]
    · rwa [lit,← eq,← keep A T i k (atq.symm ▸ qk)]
  exact ⟨(all _ ex.choose_spec).1,fun q e => (all q e).2⟩

end EfCutShadow

open EfTests EfBox EfCycle EfParent EfCutShadow in
open EfVacant (Bag) in
theorem ef1_four_forced_arrivals {n : ℕ} (size : 28 ≤ n+7) (b : Bag (n+7) → Prop)
    (L V : B n → Col) (l : Paints L) (v : Paints V) (h : supports b L V) :
    ∃ t : B n, (holes t).card = 6 ∧ three b t ∧
      ∀ C : Pos n, ∃ F : Pos n, mark F (holes t) = t ∧ coeff F (holes t) ≠ 0 ∧
        (∀ i ∈ holes t, F i ≠ C i) ∧ ∀ q, lit b t q → breaks b L V F C (holes t) q := by
  obtain ⟨t,ht,_,hits⟩ := ef1_four_simultaneous_cuts L V (pick b) l v (painted b)
  have all (C : Pos n) : three b t ∧ ∃ F : Pos n,
      mark F (holes t) = t ∧ coeff F (holes t) ≠ 0 ∧ (∀ i ∈ holes t, F i ≠ C i) ∧
      ∀ q, lit b t q → breaks b L V F C (holes t) q := by
    obtain ⟨F,e,k,ne,nz⟩ := hits C
    have core : ∀ j, (EfPaint.part (mark F (holes t)) j).Nonempty := by
      intro j
      obtain ⟨x,_,out,a⟩ := EfCycle.guard size F _ ht.le k j
      exact ⟨x,(EfPaint.mem _ _ _ _).mpr ⟨out,a⟩⟩
    have u := forced b h F C _ ht core nz
    rw [e] at u
    exact ⟨u.1,F,e,k,ne,u.2⟩
  exact ⟨t,ht,(all (fun _ => 0)).1,fun C => (all C).2⟩
