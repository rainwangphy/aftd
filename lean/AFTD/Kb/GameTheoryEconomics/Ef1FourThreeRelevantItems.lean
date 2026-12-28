import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourAvoidTwoItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourPrescribedSpareItem
import AFTD.Kb.GameTheoryEconomics.Ef1FourBlockingWalks
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_three_relevant_items

Topic: fair_division   Node: 3a7aff141f18

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For any natural number m of items, take four arbitrary real-valued set functions v on subsets of the items. Suppose there is a fixed set D of at most three items such that agent 3 assigns every bundle the same value as its intersection with D. Then there is a complete assignment of the items to the four agents such that for every i and j agent i values its own bundle at least as much as j's, either directly or after deleting one item of their union from both bundles.
-/

namespace EfSupport
open EfVacant Finset
set_option maxHeartbeats 650000
variable {m : ℕ} {u : Bag m → ℝ} {A B D X Y : Bag m} {c : Fin m}

lemma shorten (s : A ⊆ B) (one : B.card ≤ A.card + 1) : Short A B := by
  by_cases h : B.card ≤ A.card
  · exact .inl (eq_of_subset_of_card_le s h)
  obtain ⟨g,hg,e⟩ := (exists_eq_insert_iff (s := A) (t := B)).mpr ⟨s,by omega⟩
  rw [← e]
  exact .inr ⟨g,mem_insert_self _ _,(erase_insert hg).symm⟩

lemma lift_short (s : Short A (X ∩ D)) : ∃ Z, Short Z X ∧ Z ∩ D = A := by
  rcases s with rfl|⟨g,hg,rfl⟩
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr ⟨g,(mem_inter.mp hg).1,rfl⟩,erase_inter _ _ _⟩

def Bad (u : Bag m → ℝ) (A B : Bag m) : Prop :=
  (∀ Z, Short Z B → u A < u Z) ∧ ∀ Z, Short Z A → u Z < u B

lemma failure (pr : ∀ Z, u Z = u (Z ∩ D)) (d : Disjoint X Y) (bad : ¬Test u X Y) :
    Bad u (X ∩ D) (Y ∩ D) := by
  rw [test_iff d] at bad
  constructor
  · intro A s
    obtain ⟨Z,hz,rfl⟩ := lift_short s
    rw [← pr X,← pr Z]
    exact lt_of_not_ge fun h => bad (.inl ⟨_,hz,h⟩)
  intro A s
  obtain ⟨Z,hz,rfl⟩ := lift_short s
  rw [← pr Y,← pr Z]
  exact lt_of_not_ge fun h => bad (.inr ⟨_,hz,h⟩)

lemma best_fails (small : D.card ≤ 3) (hc : c ∈ A)
    (a : A ⊆ D) (b : B ⊆ D) (d : Disjoint A B)
    (top : ∀ g ∈ D, u {g} ≤ u {c}) (bad : Bad u A B) :
    2 ≤ A.card ∧ B = ∅ := by
  have sum : A.card + B.card ≤ 3 := by
    rw [← card_union_of_disjoint d]
    exact (card_le_card (union_subset a b)).trans small
  have ha := card_pos.mpr (show A.Nonempty from ⟨c,hc⟩)
  have sub : ({c} : Bag m) ⊆ A := singleton_subset_iff.mpr hc
  have size : 2 ≤ A.card := by
    by_contra! tiny
    have eq := eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)
    by_cases e : B.Nonempty
    · obtain ⟨g,hg⟩ := e
      have s := shorten (singleton_subset_iff.mpr hg) (by rw [card_singleton]; omega)
      exact (not_lt.mpr (top g (b hg))) (eq.symm ▸ bad.1 _ s)
    rw [not_nonempty_iff_eq_empty.mp e] at bad
    exact (lt_irrefl _) (bad.2 ∅ (shorten (empty_subset _) (by simp; omega)))
  refine ⟨size,?_⟩
  by_contra ne
  have hb := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
  have s := shorten sub (by rw [card_singleton]; omega)
  exact (not_lt.mpr (top g (b (mem_singleton_self _)))) (bad.2 _ s)

lemma clash (small : D.card ≤ 3) (a : A ⊆ D) (b : B ⊆ D) (large : 2 ≤ A.card)
    (hi : Bad u ∅ B) (lo : Bad u A ∅) : False := by
  have n : 2 ≤ B.card := by
    by_contra! tiny
    exact (lt_irrefl _) (hi.1 ∅ (shorten (empty_subset _) (by simp; omega)))
  have h := card_union_add_card_inter A B
  have k := (card_le_card (union_subset a b)).trans small
  have s := shorten (show A ∩ B ⊆ A from inter_subset_left) (by omega)
  have t := shorten (show A ∩ B ⊆ B from inter_subset_right) (by omega)
  exact (not_lt.mpr (hi.1 _ t).le) (lo.2 _ s)

lemma trim (v : TripleProfile m) (small : D.card ≤ 3) (hc : c ∈ D) :
    ∃ X R, Available v X R ∧ X ∩ D ⊆ {c} := by
  have : Nonempty (Fin m) := ⟨c⟩
  have bound := card_erase_of_mem hc
  have pair : ∃ a b, D.erase c ⊆ {a,b} := by
    by_cases h : (D.erase c).Nonempty
    · obtain ⟨a,ha⟩ := h
      have bb := card_erase_of_mem ha
      obtain ⟨b,s⟩ := card_le_one_iff_subset_singleton.mp
        (show ((D.erase c).erase a).card ≤ 1 by omega)
      refine ⟨a,b,?_⟩
      intro x hx
      by_cases e : x = a
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (s (mem_erase.mpr ⟨e,hx⟩)))
    exact ⟨c,c,by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
  obtain ⟨a,b,s⟩ := pair
  obtain ⟨X,R,h,na,nb⟩ := ef1_four_avoid_two_items v a b
  refine ⟨X,R,h,?_⟩
  intro x hx
  obtain ⟨hX,hD⟩ := mem_inter.mp hx
  apply mem_singleton.mpr
  by_contra ne
  rcases mem_insert.mp (s (mem_erase.mpr ⟨ne,hD⟩)) with e|e
  · exact na (e ▸ hX)
  exact nb ((mem_singleton.mp e) ▸ hX)

lemma blocked {v : TripleProfile m} {R : Fin 3 → Bag m}
    (pr : ∀ Z, u Z = u (Z ∩ D))
    (no : ¬ ∃ P T, Available v P T ∧ ∀ i, Test u P (T i)) (h : Available v X R) :
    ∃ B, B ⊆ D ∧ Disjoint (X ∩ D) B ∧ Bad u (X ∩ D) B := by
  have e : ¬ ∀ i, Test u X (R i) := fun k => no ⟨X,R,h,k⟩
  obtain ⟨i,t⟩ := not_forall.mp e
  exact ⟨_,inter_subset_right,
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (apart h i)),
    failure pr (apart h i) t⟩

end EfSupport

open EfVacant EfSupport Finset in
theorem ef1_four_three_relevant_items (m : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ)
    (D : Finset (Fin m)) (small : D.card ≤ 3) (pr : ∀ Z, v 3 Z = v 3 (Z ∩ D)) :
    ∃ f : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => univ.filter (fun g => f g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  apply (reindex v).mpr
  let w : TripleProfile m := fun i => v i.castSucc
  by_cases ne : D.Nonempty
  · obtain ⟨c,hc,top⟩ := exists_max_image D (fun g => v 3 {g}) ne
    by_contra no
    obtain ⟨X,R,h,sub⟩ := trim w small hc
    obtain ⟨B,b,d,hi⟩ := blocked pr no h
    have e : X ∩ D = ∅ := by
      by_contra nz
      obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr nz
      have hit : c ∈ X ∩ D := (mem_singleton.mp (sub hg)) ▸ hg
      have bad := (best_fails small hit inter_subset_right b d top hi).1
      have upper := card_le_card sub
      rw [card_singleton] at upper
      omega
    rw [e] at hi
    obtain ⟨Y,T,k,cy⟩ := ef1_four_prescribed_spare_item w c
    obtain ⟨A,a,d',lo⟩ := blocked pr no k
    obtain ⟨big,rfl⟩ := best_fails small (mem_inter.mpr ⟨cy,hc⟩) inter_subset_right a d' top lo
    exact clash small inter_subset_right b big hi lo
  rw [not_nonempty_iff_eq_empty.mp ne] at pr
  obtain ⟨R,s,q⟩ := EfPair.strong w
  refine ⟨_,R,EfPair.use_safe s q,fun i => .inl ?_⟩
  rw [pr (R i),pr (EfAnchor.rest R)]
  simp
