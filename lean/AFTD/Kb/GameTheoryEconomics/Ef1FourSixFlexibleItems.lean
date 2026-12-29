import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSpareForks
import AFTD.Kb.GameTheoryEconomics.Ef1FourUnpad
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightStep
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation

/-!
# ef1_four_six_flexible_items

Topic: fair_division   Node: da70d52059d1

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. Pad with 28 items and strictly refine each real set valuation independently.

For any three real set valuations and four slots, fix all but at most six items. For any excluded slot commit at most one more item, leaving at most five items and keeping all three other slots possible as spares. For any of these three, commit at most one more, leaving at most four and keeping that slot and at least one different spare possible. For either choice commit at most one more, leaving at most three. These last items can be distributed with at most one on the chosen spare and at most two on the spare and any one other slot combined. The three observers can then be seated on the remaining slots with EF1 against all four slots using only last-pool deletions, one in total per comparison. Seats and completions may depend on the choices.
-/

namespace EfFlex
open EfBox EfCycle EfCover EfTests EfParent EfAlt Finset
open EfVacant (Bag TripleProfile)
open EfUnpad (realPart real_mem real_erase dummy_erase)
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

abbrev Plan (m : ℕ) := Fin m → Option Col
variable {m : ℕ}
def left (P : Plan m) := univ.filter (fun x => P x = none)
def core (P : Plan m) (s : Col) := univ.filter (fun x => P x = some s)

/-- Commit at most one further item and leave at most k undecided. -/
def advance (P Q : Plan m) (k : ℕ) :=
  (∀ s, core P s ⊆ core Q s) ∧ (left P \ left Q).card ≤ 1 ∧ (left Q).card ≤ k

/-- Fill the remaining slots and let the three observers sit at distinct
slots avoiding t. Each comparison permits a deletion only from the
remaining pool. The spare receives at most one new item, the spare together with each other slot gets at most two. -/
def finish (v : TripleProfile m) (P : Plan m) (t : Col) :=
  ∃ A : Col → Bag m, (∀ x, ∃! j, x ∈ A j) ∧ (∀ j, core P j ⊆ A j) ∧
    (A t \ core P t).card ≤ 1 ∧ (∀ j, (A t \ core P t).card + (A j \ core P j).card ≤ 2) ∧
    ∃ r : Fin 3 → Col, Function.Injective r ∧ (∀ i, r i ≠ t) ∧
      ∀ i j, v i (A j) ≤ v i (A (r i)) ∨
        ∃ x ∈ A (r i) ∪ A j, x ∈ left P ∧ v i ((A j).erase x) ≤ v i ((A (r i)).erase x)

def optionAt (v : TripleProfile m) (P : Plan m) (j : Col) :=
  ∃ R, advance P R 3 ∧ finish v R j

def pairAt (v : TripleProfile m) (P : Plan m) (j : Col) :=
  ∃ U, advance P U 4 ∧ optionAt v U j ∧ ∃ k, k ≠ j ∧ optionAt v U k

def pull (p : B (m+21)) : Plan m :=
  fun x => (p (Fin.castAdd 28 x)).map (fun a => move a (EfEight.offset (Fin.castAdd 28 x)))

lemma cores (p : B (m+21)) (s : Col) :
    core (pull p) s = realPart (EfPaint.part p s) := by
  ext x
  rw [core,mem_filter,real_mem,EfPaint.part,mem_filter]
  simp only [mem_univ,true_and]
  change (p (Fin.castAdd 28 x)).map (fun a => move a (EfEight.offset (Fin.castAdd 28 x))) =
    some s ↔ p (Fin.castAdd 28 x) = some (move s (EfEight.offset (Fin.castAdd 28 x)))
  cases e : p (Fin.castAdd 28 x) with
  | none => simp
  | some a => simp only [Option.map_some,Option.some.injEq]; exact (EfPaint.undo _ _ _).symm

lemma count (X : Bag (m+28)) : (realPart X).card ≤ X.card := by
  have inj : Function.Injective (Fin.castAdd 28 : Fin m → Fin (m+28)) := Fin.castAdd_injective _ _
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact (real_mem _ _).mp hx

lemma diff (X Y : Bag (m+28)) :
    (realPart X \ realPart Y).card ≤ (X \ Y).card := by
  have eq : realPart X \ realPart Y = realPart (X \ Y) := by ext x; simp [real_mem]
  rw [eq]
  exact count _

lemma unfilled (p : B (m+21)) : left (pull p) = realPart (holes p) := by
  ext x
  rw [left,mem_filter,real_mem,holes,mem_filter]
  simp only [mem_univ,true_and]
  change (p (Fin.castAdd 28 x)).map (fun a => move a (EfEight.offset (Fin.castAdd 28 x))) =
    none ↔ p (Fin.castAdd 28 x) = none
  cases p (Fin.castAdd 28 x) <;> simp

lemma progress {p q : B (m+21)} {k : ℕ} (ref : Refines q p)
    (hp : (holes p).card = k+1) (hq : (holes q).card = k) : advance (pull p) (pull q) k := by
  have sub : holes q ⊆ holes p := by
    intro i h
    have he := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases e : p i with
    | none => rfl
    | some a => exact (by rw [ref i a e] at he; cases he)
  refine ⟨?_,?_,?_⟩
  · intro s x h
    rw [cores] at h ⊢
    exact (real_mem _ _).mpr (EfLightLink.grows ref _ ((real_mem _ _).mp h))
  · rw [unfilled,unfilled]
    refine (diff _ _).trans ?_
    rw [card_sdiff_of_subset sub,hp,hq]
    omega
  rw [unfilled]
  exact (count _).trans hq.le

variable {v : TripleProfile m} {w : TripleProfile (m+28)}

def refinesValues (v : TripleProfile m) (w : TripleProfile (m+28)) :=
  ∀ i X Y, w i X ≤ w i Y → v i (realPart X) ≤ v i (realPart Y)

lemma project {p : B (m+21)} {t : Col} (weak : refinesValues v w)
    (h : EfLightBoard.Light w p t) : finish v (pull p) t := by
  obtain ⟨G,r,seat,ct,c⟩ := h
  refine ⟨fun j => realPart (whole G j),?_,?_,?_,?_,r,seat.inj,seat.vacant,?_⟩
  · intro x
    simp only [real_mem]
    refine ⟨physical G (Fin.castAdd 28 x),?_,?_⟩
    · simp [whole,EfPaint.mem]
    intro j hj
    exact ((EfPaint.mem G ∅ j _).mp hj).2.symm
  · intro j x hx
    rw [cores,real_mem] at hx
    rw [real_mem]
    have ref : Refines (mark G ∅) p := by
      intro i a e
      rcases seat.fits i with z|z
      · rw [z] at e
        cases e
      simpa only [mark,notMem_empty,if_false,← z] using e
    exact EfLightLink.grows ref j hx
  · rw [cores]
    exact (diff _ _).trans ct
  · intro j
    rw [cores,cores]
    exact (Nat.add_le_add (diff _ _) (diff _ _)).trans (c j)
  intro i j
  rcases seat.ok i j with z|⟨g,hg,hp,z⟩
  · exact Or.inl (weak _ _ _ z)
  have a := weak _ _ _ z
  by_cases real : ∃ x : Fin m, Fin.castAdd 28 x = g
  · obtain ⟨x,rfl⟩ := real
    rw [real_erase,real_erase] at a
    rw [mem_union] at hg
    exact Or.inr ⟨x,by rwa [mem_union,real_mem,real_mem],
      by rw [unfilled,real_mem]; exact mem_filter.mpr ⟨mem_univ _,hp⟩,a⟩
  rw [dummy_erase _ _ real,dummy_erase _ _ real] at a
  exact Or.inl a

lemma offers {u r : B (m+21)} {j : Col} (weak : refinesValues v w)
    (hu : (holes u).card = 4) (h : EfLightLink.Child w u r j) :
    optionAt v (pull u) j :=
  ⟨pull r,progress h.1 hu h.2.1,project weak h.2.2.1⟩

lemma fork {p : B (m+21)} {j : Col} (weak : refinesValues v w)
    (hp : (holes p).card = 5) (h : EfLightLink.Fork w p j) : pairAt v (pull p) j := by
  obtain ⟨u,ref,hu,r,r',k,ne,_,a,b⟩ := h
  exact ⟨pull u,progress ref hp hu,offers weak hu a,k,ne.symm,offers weak hu b⟩

end EfFlex

open EfFlex EfBox in
open EfVacant (TripleProfile) in
theorem ef1_four_six_flexible_items {m : ℕ} (v : TripleProfile m) :
    ∃ P : Plan m, (left P).card ≤ 6 ∧ ∀ q : Col, ∃ Q, EfFlex.advance P Q 5 ∧
      ∀ j, j ≠ q → pairAt v Q j := by
  choose w inj weak using fun i =>
    EfUnpad.refine_values (fun A : EfVacant.Bag (m+28) => v i (EfUnpad.realPart A))
  obtain ⟨t,ht,_,good⟩ := ef1_four_spare_forks (n := m+21) (by omega) w inj
  refine ⟨pull t,?_,?_⟩
  · rw [unfilled]
    exact (count _).trans ht.le
  intro q
  obtain ⟨p,ref,hp,h⟩ := good q
  exact ⟨pull p,progress ref ht hp,fun j ne => EfFlex.fork weak hp (h j ne)⟩
