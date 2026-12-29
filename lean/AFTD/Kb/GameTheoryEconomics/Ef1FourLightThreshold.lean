import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixFlexibleItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightStep
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourUnpad
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_light_threshold

Topic: fair_division   Node: e95497e87045

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. Use independent lower and upper colors in the two erasure flags.

Given any three valuations on four slots and a fourth real valuation w, there is a partial assignment leaving at most three items admitting a light EF1 completion for the three. The w-score of some partial bundle is bracketed at every slot by the unchanged bundle and one of its shortenings by at most one item.
-/

namespace EfThreshold
open EfBox EfCycle EfTests EfParent EfLightBoard EfFlex Finset
open EfVacant (Bag TripleProfile)
open EfPaint (part paint paints)
open EfUnpad (realPart real_mem)
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000
variable {n m : ℕ}

/-- All four scores can reach the threshold or fall to it, in either case
by removing at most one item. -/
def Bracket (w : Bag m → ℝ) (S : Col → Bag m) (z : ℝ) :=
  ∀ s, ∃ X Y : Bag m, X ⊆ S s ∧ (S s \ X).card ≤ 1 ∧ w X ≤ z ∧
    Y ⊆ S s ∧ (S s \ Y).card ≤ 1 ∧ z ≤ w Y ∧ (X = S s ∨ Y = S s)

lemma flag (L U : B n → Col) (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧ upper U F a b c d e f = 1 ∧ lowerStep L F a b c ≠ 0 := by
  have h : total (both L U) ≠ 0 := by rw [EfTests.evaluate l u]; decide
  unfold total mass pin at h
  obtain ⟨a,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨d,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨e,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨f,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨F,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  split at h
  · unfold slot both at h
    obtain ⟨p,wt⟩ := mul_ne_zero_iff.mp h
    obtain ⟨lo,hi⟩ := mul_ne_zero_iff.mp p
    unfold EfTests.weight at wt
    split at wt
    · rename_i card
      exact ⟨a,b,c,d,e,f,F,card,wt,(EfCycle.one_of_full _ _ _ _ hi).1,lo⟩
    exact (wt rfl).elim
  exact (h rfl).elim

lemma bracket (G : EfBridge.Frame m) (w : Bag m → ℝ) (q : Col)
    (sorted : StrictMono (fun s => w (G.S s))) (u : EfBridge.up G w q) :
    Bracket w G.S (w (G.S q)) := by
  intro s
  have cut : (G.S s \ (G.S s \ G.U s)).card ≤ 1 := by
    refine (card_le_card (show G.S s \ (G.S s \ G.U s) ⊆ G.U s from ?_)).trans
      (card_le_one.mpr (G.one s))
    intro i hi
    simp only [mem_sdiff] at hi
    by_contra h
    exact hi.2 ⟨hi.1,h⟩
  have keep : (G.S s \ G.S s).card ≤ 1 := by simp
  rcases lt_trichotomy s q with h|e|h
  · exact ⟨G.S s,G.S s \ G.U s,Subset.rfl,keep,(sorted h).le,
        sdiff_subset,cut,((u s).1 h).le,Or.inl rfl⟩
  · subst s
    exact ⟨_,_,Subset.rfl,keep,le_rfl,Subset.rfl,keep,le_rfl,Or.inl rfl⟩
  exact ⟨G.S s \ G.U s,G.S s,sdiff_subset,cut,((u s).2 h).le,Subset.rfl,keep,
    (sorted h).le,Or.inr rfl⟩

lemma strict (size : 28 ≤ n+7) (v : TripleProfile (n+7)) (w : Bag (n+7) → ℝ)
    (hi : ∀ i, Function.Injective (v i)) (hw : Function.Injective w) :
    ∃ (p : B n) (t q : Col), (holes p).card = 3 ∧ Light v p t ∧
      Bracket w (part p) (w (part p q)) := by
  obtain ⟨a,b,c,d,e,f,F,hc,nz,up,lo⟩ := flag _ _ (activePaints v) (paints w)
  obtain ⟨σ,G,q,he,_,sorted,u⟩ := EfPaint.upper_frame size F a b c d e f hc nz w hw up
  have rich (s : Col) : (part (mark F {c,b,a}) s).Nonempty := by
    obtain ⟨j,rfl⟩ := σ.surjective s
    obtain ⟨x,hx,_⟩ := G.keep j
    exact ⟨x,by rwa [← he]⟩
  have h : ({c,b,a} : Finset _).card = 3 := card_triple_eq_three_iff.mpr (lowerDistinct hc)
  obtain ⟨t,seat⟩ := ef1_four_light_step v hi F a b c h rich lo
  refine ⟨_,t,σ q,by rw [holes_mark,h],seat,?_⟩
  intro s
  obtain ⟨j,rfl⟩ := σ.surjective s
  rw [← he j,← he q]
  exact bracket G w q sorted u j

lemma reflSub {X Y : Bag (m+28)} (h : X ⊆ Y) : realPart X ⊆ realPart Y := by
  intro x hx
  exact (real_mem _ _).mpr (h ((real_mem _ _).mp hx))

lemma unpad {w : Bag m → ℝ} {u : Bag (m+28) → ℝ}
    (weak : ∀ X Y, u X ≤ u Y → w (realPart X) ≤ w (realPart Y))
    {p : B (m+21)} {q : Col} (h : Bracket u (part p) (u (part p q))) :
    Bracket w (core (pull p)) (w (core (pull p) q)) := by
  intro s
  obtain ⟨X,Y,hx,cx,ax,hy,cy,ay,o⟩ := h s
  rw [cores,cores]
  refine ⟨_,_,reflSub hx,(EfFlex.diff _ _).trans cx,weak _ _ ax,
    reflSub hy,(EfFlex.diff _ _).trans cy,weak _ _ ay,?_⟩
  exact o.imp (congrArg realPart) (congrArg realPart)

end EfThreshold

open EfThreshold EfFlex EfBox in
open EfVacant (Bag TripleProfile) in
theorem ef1_four_light_threshold {m : ℕ} (v : TripleProfile m) (w : Bag m → ℝ) :
    ∃ (P : Plan m) (t q : Col), (left P).card ≤ 3 ∧ finish v P t ∧
      Bracket w (core P) (w (core P q)) := by
  choose v' hi weak using fun i =>
    EfUnpad.refine_values (fun X : Bag (m+28) => v i (EfUnpad.realPart X))
  obtain ⟨u,hu,s⟩ := EfUnpad.refine_values (fun X : Bag (m+28) => w (EfUnpad.realPart X))
  obtain ⟨p,t,q,h,seat,k⟩ := EfThreshold.strict (n := m+21) (by omega) v' u hi hu
  refine ⟨pull p,t,q,?_,EfFlex.project weak seat,EfThreshold.unpad s k⟩
  rw [unfilled]
  exact (EfFlex.count _).trans h.le
