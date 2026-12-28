import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_quiet_pool_obstruction

Topic: fair_division   Node: b3818d26fb15

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. A bundle z is possible if it is a shortening of the spare in some seating for v. With nine items there are three identical valuations with a seating whose spare is a singleton. For these valuations there is no seating for which each observer values every subset of the spare at most as much as their own assigned bundle, and for each assigned bundle some shortening is possible.
-/

namespace EfQuiet
open Finset EfVacant
set_option maxHeartbeats 1000000

def core : Bag 9 := {0, 1, 2}
def pool : Bag 9 := {3}
def seats : Fin 3 → Bag 9 := ![{0,1,2,4,5}, {6,7}, {8}]

def score (X : Bag 9) : ℕ :=
  if X = ∅ then 3 else if X = core then 4 else if X = pool then 0
  else if 0 < (X ∩ core).card ∧ X.card ≤ (X ∩ core).card + 1 then 2 else 1

def profile : TripleProfile 9 := fun _ X => (score X : ℝ)

lemma witness : Available profile pool seats := by
  have p : pool = EfAnchor.rest seats := by decide
  have lo : score (EfAnchor.rest seats) = 0 := by decide
  have hi : ∀ i, score (seats i) = 1 := by decide
  rw [p]
  apply EfAnchor.complete
  · decide
  · intro i
    left
    simp [profile, lo, hi]
  · intro i j
    left
    simp [profile, hi]

variable {X Y Z : Bag 9} {T : Fin 3 → Bag 9}

lemma cover (h : Available profile X T) (g : Fin 9) :
    g ∈ X ∨ g ∈ T 0 ∨ g ∈ T 1 ∨ g ∈ T 2 := by
  obtain ⟨⟨A,part,f,inj,t,ne,rfl,eq⟩,_⟩ := h
  obtain ⟨k,hk,_⟩ := part g
  have a := ne 0
  have b := ne 1
  have c := ne 2
  have u : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (inj e)
  have w : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (inj e)
  have r : f 1 ≠ f 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (inj e)
  have e : k = t ∨ k = f 0 ∨ k = f 1 ∨ k = f 2 := by omega
  rw [eq, eq, eq]
  rcases e with rfl|rfl|rfl|rfl
  · exact .inl hk
  · exact .inr (.inl hk)
  · exact .inr (.inr (.inl hk))
  · exact .inr (.inr (.inr hk))

lemma counts (h : Available profile X T) (D : Bag 9) :
    (X ∩ D).card + (T 0 ∩ D).card + (T 1 ∩ D).card + (T 2 ∩ D).card = D.card := by
  have e : X ∩ D ∪ (T 0 ∩ D) ∪ (T 1 ∩ D) ∪ (T 2 ∩ D) = D := by
    ext g
    simp only [mem_union, mem_inter]
    have := cover h g
    tauto
  have cut {A B : Bag 9} (ab : Disjoint A B) : Disjoint (A ∩ D) (B ∩ D) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp ab (mem_inter.mp a).1 (mem_inter.mp b).1
  have e0 := cut (apart h 0)
  have e1 := disjoint_union_left.mpr ⟨cut (apart h 1),cut (EfAnchor.apart2 h 0 1 (by decide))⟩
  have e2 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨cut (apart h 2),cut (EfAnchor.apart2 h 0 2 (by decide))⟩,
      cut (EfAnchor.apart2 h 1 2 (by decide))⟩
  rw [← card_union_of_disjoint e0, ← card_union_of_disjoint e1,
    ← card_union_of_disjoint e2, e]

lemma shrink (h : Short Y X) :
    X.card ≤ Y.card + 1 ∧ (Y ∩ core).card ≤ (X ∩ core).card ∧
    (X ∩ core).card ≤ (Y ∩ core).card + 1 ∧
    Y.card + (X ∩ core).card ≤ X.card + (Y ∩ core).card := by
  rcases h with rfl|⟨g,hg,rfl⟩
  · omega
  have b : X ∩ core ⊆ insert g (X.erase g ∩ core) := by
    intro x hx
    obtain ⟨x1,x2⟩ := mem_inter.mp hx
    by_cases xg : x = g
    · exact mem_insert.mpr (.inl xg)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨xg,x1⟩,x2⟩))
  have s := (card_le_card b).trans (card_insert_le _ _)
  have l : (X.erase g ∩ core).card ≤ (X ∩ core).card :=
    card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)
  have := card_erase_add_one hg
  omega

lemma large_score (hp : 0 < (Y ∩ core).card) (hy : Y.card ≤ (Y ∩ core).card + 1) :
    2 ≤ score Y := by
  have ne : Y ≠ pool := by
    intro he
    rw [he] at hp
    exact (by decide : ¬ 0 < (pool ∩ core).card) hp
  simp only [score, if_neg ne, if_pos (And.intro hp hy)]
  split_ifs <;> omega

lemma small_size (h : 2 ≤ score Y) :
    Y.card ≤ 2 * (Y ∩ core).card := by
  by_cases e : Y = ∅
  · simp [e]
  by_cases c : Y = core
  · rw [c]
    decide
  simp only [score, if_neg e, if_neg c] at h
  split_ifs at h <;> omega

lemma holder (i : Fin 3) (a : Available profile X T)
    (hi : ∀ Y, Short Y X → 2 ≤ score Y) :
    (T i).card ≤ 1 + 2 * (T i ∩ core).card := by
  have ex : ∃ Y, Short Y (T i) ∧ 2 ≤ score Y := by
    rcases (test_iff (apart a i).symm).mp (a.2.1 i) with ⟨Y,y,u⟩|⟨Y,y,u⟩
    · have b : score Y ≤ score (T i) := by
        unfold profile at u
        exact_mod_cast u
      exact ⟨_,.inl rfl,(hi _ y).trans b⟩
    · have b : score X ≤ score Y := by
        unfold profile at u
        exact_mod_cast u
      exact ⟨_,y,(hi _ (.inl rfl)).trans b⟩
  obtain ⟨Y,y,u⟩ := ex
  have := small_size u
  obtain ⟨b,c,_⟩ := shrink y
  omega

lemma unavailable (h : Short Z core) : ¬ possible profile Z := by
  rintro ⟨X,T,a,hx⟩
  have dc : core.card = 3 := by decide
  have za := shrink h
  rw [inter_self] at za
  have zb := shrink hx
  have hi (Y) (y : Short Y X) : 2 ≤ score Y := by
    have yc := shrink y
    exact large_score (by omega) (by omega)
  have p := counts a univ
  simp only [inter_univ, card_univ, Fintype.card_fin] at p
  have q := counts a core
  have h0 := holder 0 a hi
  have h1 := holder 1 a hi
  have h2 := holder 2 a hi
  omega

lemma obstruct :
    ¬ ∃ X T, Available profile X T ∧
      (∀ i Z, Z ⊆ X → profile i Z ≤ profile i (T i)) ∧
      ∀ i, ∃ z, Short z (T i) ∧ possible profile z := by
  rintro ⟨X,T,a,quiet,ok⟩
  have empty (i : Fin 3) : T i = ∅ := by
    have u := quiet i ∅ (empty_subset _)
    have b : score ∅ ≤ score (T i) := by
      unfold profile at u
      exact_mod_cast u
    rw [show score ∅ = 3 by decide] at b
    have ne : T i ≠ core := by
      intro e
      obtain ⟨z,hz,p⟩ := ok i
      rw [e] at hz
      exact unavailable hz p
    by_contra bad
    simp only [score, if_neg bad, if_neg ne] at b
    split_ifs at b <;> omega
  have sub : core ⊆ X := by
    intro g _
    simpa [empty] using cover a g
  have u := quiet 0 core sub
  have b : score core ≤ score (T 0) := by
    unfold profile at u
    exact_mod_cast u
  rw [empty] at b
  exact (by decide : ¬ score core ≤ score ∅) b

end EfQuiet

open EfVacant Finset EfQuiet in
theorem ef1_four_quiet_pool_obstruction :
    ∃ (v : TripleProfile 9) (P : Bag 9) (R : Fin 3 → Bag 9),
      (∀ i j, v i = v j) ∧ P.card = 1 ∧ Available v P R ∧
      ¬ ∃ X T, Available v X T ∧ (∀ i Z, Z ⊆ X → v i Z ≤ v i (T i)) ∧
        ∀ i, ∃ z, Short z (T i) ∧ possible v z :=
  ⟨profile,pool,seats,fun _ _ => rfl,by decide,witness,obstruct⟩
