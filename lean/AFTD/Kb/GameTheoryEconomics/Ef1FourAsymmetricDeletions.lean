import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightThreshold
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixFlexibleItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_asymmetric_deletions

Topic: fair_division   Node: 4cffdfb5e516

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. In the light threshold theorem delete the last arrivals and then at most one threshold item from each bundle.

Every four arbitrary real set valuations admit a complete allocation giving the first three agents EF1, with one deletion total per comparison. The fourth can shorten its bundle by at most two items once and each rival bundle by at most three items, using at most four deletions total per pair, and then weakly prefers its shortened bundle to every shortened rival.
-/

namespace EfAsym
open EfBox EfThreshold EfFlex Finset
open EfVacant (Bag TripleProfile Test Available)
set_option maxHeartbeats 1600000
variable {m : ℕ}

lemma changes {X Y Z : Bag m} (h : X ⊆ Y) (g : Y ⊆ Z) :
    (Z \ X).card = (Z \ Y).card + (Y \ X).card := by
  rw [card_sdiff_of_subset (h.trans g),card_sdiff_of_subset g,card_sdiff_of_subset h]
  have := card_le_card h
  have := card_le_card g
  omega

lemma sit {v : TripleProfile m} {P : Plan m} {t : Col} (h : finish v P t) :
    ∃ (A : Col → Bag m) (r : Fin 3 → Col),
      Available v (A t) (fun i => A (r i)) ∧ (∀ j, core P j ⊆ A j) ∧
      (A t \ core P t).card ≤ 1 ∧
      ∀ j, (A t \ core P t).card + (A j \ core P j).card ≤ 2 := by
  obtain ⟨A,hA,g,c,d,r,inje,ne,good⟩ := h
  have ok (i : Fin 3) (s : Col) : Test (v i) (A (r i)) (A s) := by
    rcases good i s with le|⟨x,hx,_,le⟩
    · exact Or.inl le
    exact Or.inr ⟨x,hx,le⟩
  exact ⟨A,r,⟨⟨A,hA,r,inje,t,ne,rfl,fun _ => rfl⟩,fun i => ok i t,
    fun i j => ok i (r j)⟩,g,c,d⟩

end EfAsym

open EfThreshold EfFlex EfAsym EfBox in
open EfVacant (Bag TripleProfile Available) in
theorem ef1_four_asymmetric_deletions {m : ℕ} (v : TripleProfile m) (w : Bag m → ℝ) :
    ∃ (X Y : Bag m) (R S : Fin 3 → Bag m), Available v X R ∧ Y ⊆ X ∧
      (X \ Y).card ≤ 2 ∧ ∀ i, S i ⊆ R i ∧ (R i \ S i).card ≤ 3 ∧
        (X \ Y).card + (R i \ S i).card ≤ 4 ∧ w (S i) ≤ w Y := by
  obtain ⟨P,t,q,_,h,b⟩ := ef1_four_light_threshold v w
  obtain ⟨A,r,ok,g,c,d⟩ := EfAsym.sit h
  obtain ⟨_,Y,_,_,_,hy,dy,ay,_⟩ := b t
  have smaller (j : Col) : ∃ B : Bag m, B ⊆ core P j ∧ (core P j \ B).card ≤ 1 ∧
      w B ≤ w (core P q) := by
    obtain ⟨B,_,a,e,k,_⟩ := b j
    exact ⟨B,a,e,k⟩
  choose T sub card good using smaller
  refine ⟨A t,Y,fun i => A (r i),fun i => T (r i),ok,hy.trans (g _),?_,?_⟩
  · rw [changes hy (g t)]
    omega
  intro i
  refine ⟨(sub _).trans (g _),?_,?_,(good _).trans ay⟩
  · rw [changes (sub _) (g _)]
    have f := d (r i)
    have e := card (r i)
    omega
  rw [changes (sub _) (g _),changes hy (g t)]
  have f := d (r i)
  have e := card (r i)
  omega
