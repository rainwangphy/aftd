import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary

/-!
# balanced_reservation_obstructions

Topic: fair_division   Node: bb926a9b898a

Provenance: original. Related work: IN-3145. Limits of the reservation approach to arXiv:2612.29275 §7. Compare the one unknown agent in arXiv:1811.10859 §5.1. Experiments 86173 and 86196. No claim of failure for the original problem.

Two assertions about approved sets of items and complete allocations to n slots, with no balance assumption. First, for any n ≥ 8 and m > n, there exist three sets of approved items of size at most n−2 each. Under every allocation there are an observer i, a set L of at most n−3 slots and a slot a in L such that every slot outside L misses the approved set of i, and a still meets it after every deletion of at most one item from a. Second, whenever n < m ≤ 2(n−2), there exist n−2 approved sets of size at most two each. Under every allocation and every choice of a deletion of at most one item from each slot, there are an observer i, a set L of at most two slots and a slot a in L such that every slot outside L misses the approved set of i and a still meets that set after its chosen deletion.
-/

set_option maxHeartbeats 1000000
open Finset BDel

namespace ThreeReserve
variable {m n : ℕ}

lemma collapse (σ : Fin m → Fin n) (R : Finset (Fin m)) (big : n < R.card) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ σ x = σ y := by
  by_contra! no
  have inj : Set.InjOn σ R := by
    intro x hx y hy e
    exact Classical.byContradiction fun h => no x hx y hy h e
  have le := card_le_univ (R.image σ)
  rw [card_image_iff.mpr inj,Fintype.card_fin] at le
  exact not_le_of_gt big le

lemma marks (hn : 8 ≤ n) (hm : n < m) :
    ∃ R : Finset (Fin m), n < R.card ∧ ∃ F : Fin 3 → Finset (Fin m),
      (∀ i, (F i).card ≤ n - 2) ∧ ∀ x ∈ R, ∀ y ∈ R, ∃ i, x ∈ F i ∧ y ∈ F i := by
  obtain ⟨R,_,rc⟩ := exists_subset_card_eq (show n+1 ≤ (univ : Finset (Fin m)).card by simpa using hm)
  obtain ⟨A,ar,ac⟩ := exists_subset_card_eq (show 3 ≤ R.card by omega)
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq (show 3 ≤ (R \ A).card by
    rw [card_sdiff_of_subset ar];omega)
  have br : B ⊆ R := bs.trans sdiff_subset
  let F : Fin 3 → Finset (Fin m) := ![R \ A, R \ B, A ∪ B]
  refine ⟨R,by omega,F,?_,?_⟩
  · intro i
    fin_cases i
    · change (R \ A).card ≤ _
      rw [card_sdiff_of_subset ar]
      omega
    · change (R \ B).card ≤ _
      rw [card_sdiff_of_subset br]
      omega
    change (A ∪ B).card ≤ _
    exact (card_union_le _ _).trans (by omega)
  intro x xr y yr
  by_cases h : x ∈ R \ A ∧ y ∈ R \ A
  · exact ⟨0,h⟩
  by_cases g : x ∈ R \ B ∧ y ∈ R \ B
  · exact ⟨1,g⟩
  refine ⟨2,?_⟩
  change x ∈ A ∪ B ∧ y ∈ A ∪ B
  have xa : x ∈ B → x ∉ A := fun h => (mem_sdiff.mp (bs h)).2
  have ya : y ∈ B → y ∉ A := fun h => (mem_sdiff.mp (bs h)).2
  simp only [mem_sdiff,mem_union] at *
  tauto

lemma trap (σ : Fin m → Fin n) (F : Finset (Fin m)) (fs : F.card ≤ n-2)
    {x y : Fin m} (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) (eq : σ x = σ y) :
    ∃ (L : Finset (Fin n)) (a : Fin n), L.card ≤ n - 3 ∧ a ∈ L ∧
      (∀ j, j ∉ L → Disjoint (bundle_of σ j) F) ∧
      ∀ Y ⊆ bundle_of σ a, Y.card ≤ 1 → ((bundle_of σ a \ Y) ∩ F).Nonempty := by
  have short : (F.image σ).card < F.card := by
    apply lt_of_le_of_ne card_image_le
    intro same
    exact ne (card_image_iff.mp same hx hy eq)
  refine ⟨F.image σ,σ x,by omega,mem_image_of_mem _ hx,?_,?_⟩
  · intro j outside
    rw [disjoint_left]
    intro t ht ft
    exact outside (mem_image.mpr ⟨t,ft,bmem.mp ht⟩)
  intro Y _ small
  by_cases xn : x ∈ Y
  · have yn : y ∉ Y := fun h => ne (card_le_one_iff.mp small xn h)
    exact ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨bmem.mpr eq.symm,yn⟩,hy⟩⟩
  exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨bmem.mpr rfl,xn⟩,hx⟩⟩

end ThreeReserve

theorem balanced_three_reserve_obstruction {n m : ℕ} (hn : 8 ≤ n) (hm : n < m) :
    ∃ F : Fin 3 → Finset (Fin m), (∀ i, (F i).card ≤ n - 2) ∧
      ∀ σ : Fin m → Fin n, ∃ (i : Fin 3) (L : Finset (Fin n)) (a : Fin n),
        L.card ≤ n - 3 ∧ a ∈ L ∧
        (∀ j, j ∉ L → Disjoint (bundle_of σ j) (F i)) ∧
        ∀ Y ⊆ bundle_of σ a, Y.card ≤ 1 → ((bundle_of σ a \ Y) ∩ F i).Nonempty := by
  obtain ⟨R,rc,F,fs,pair⟩ := ThreeReserve.marks hn hm
  refine ⟨F,fs,fun σ => ?_⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := ThreeReserve.collapse σ R rc
  obtain ⟨i,xi,yi⟩ := pair x hx y hy
  exact ⟨i,ThreeReserve.trap σ (F i) (fs i) xi yi ne eq⟩

theorem balanced_two_reserved_obstruction {n m : ℕ} (hm : n < m) (hi : m ≤ 2 * (n-2)) :
    ∃ F : Fin (n-2) → Finset (Fin m), (∀ i, (F i).card ≤ 2) ∧
      ∀ (σ : Fin m → Fin n) (Y : Fin n → Finset (Fin m)),
        (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) →
        ∃ (i : Fin (n-2)) (L : Finset (Fin n)) (a : Fin n),
          L.card ≤ 2 ∧ a ∈ L ∧
          (∀ j, j ∉ L → Disjoint (bundle_of σ j) (F i)) ∧
          ((bundle_of σ a \ Y a) ∩ F i).Nonempty := by
  let owner (x : Fin m) : Fin (n-2) := ⟨x.val / 2,by omega⟩
  let F (i : Fin (n-2)) := univ.filter fun x : Fin m => owner x = i
  have size (i) : (F i).card ≤ 2 := by
    let bit (x : Fin m) : Fin 2 := ⟨x.val % 2,by omega⟩
    have inj : Set.InjOn bit (F i) := by
      intro x hx y hy eq
      have e := congrArg Fin.val (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
      have f := congrArg Fin.val eq
      change x.val / 2 = y.val / 2 at e
      change x.val % 2 = y.val % 2 at f
      exact Fin.ext (by omega)
    rw [← card_image_iff.mpr inj]
    simpa using card_le_univ ((F i).image bit)
  refine ⟨F,size,fun σ Y small => ?_⟩
  obtain ⟨x,_,y,_,ne,eq⟩ := ThreeReserve.collapse σ univ (by simpa using hm)
  have ex : ∃ z : Fin m, σ z = σ x ∧ z ∉ Y (σ x) := by
    by_cases h : x ∈ Y (σ x)
    · exact ⟨y,eq.symm,fun t => ne (card_le_one_iff.mp (small _).2 h t)⟩
    exact ⟨x,rfl,h⟩
  obtain ⟨z,zx,zout⟩ := ex
  have hz : z ∈ F (owner z) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  refine ⟨owner z,(F (owner z)).image σ,σ x,card_image_le.trans (size _),
    mem_image.mpr ⟨z,hz,zx⟩,?_,z,mem_inter.mpr ⟨mem_sdiff.mpr ⟨bmem.mpr zx,zout⟩,hz⟩⟩
  intro j out
  exact disjoint_left.mpr (fun t ht hit => out (mem_image.mpr ⟨t,hit,bmem.mp ht⟩))

theorem balanced_reservation_obstructions :
    (∀ {n m : ℕ} (hn : 8 ≤ n) (hm : n < m),
    ∃ F : Fin 3 → Finset (Fin m), (∀ i, (F i).card ≤ n - 2) ∧
      ∀ σ : Fin m → Fin n, ∃ (i : Fin 3) (L : Finset (Fin n)) (a : Fin n),
        L.card ≤ n - 3 ∧ a ∈ L ∧
        (∀ j, j ∉ L → Disjoint (bundle_of σ j) (F i)) ∧
        ∀ Y ⊆ bundle_of σ a, Y.card ≤ 1 → ((bundle_of σ a \ Y) ∩ F i).Nonempty) ∧
    (∀ {n m : ℕ} (hm : n < m) (hi : m ≤ 2 * (n-2)),
    ∃ F : Fin (n-2) → Finset (Fin m), (∀ i, (F i).card ≤ 2) ∧
      ∀ (σ : Fin m → Fin n) (Y : Fin n → Finset (Fin m)),
        (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) →
        ∃ (i : Fin (n-2)) (L : Finset (Fin n)) (a : Fin n),
          L.card ≤ 2 ∧ a ∈ L ∧
          (∀ j, j ∉ L → Disjoint (bundle_of σ j) (F i)) ∧
          ((bundle_of σ a \ Y a) ∩ F i).Nonempty) := by
  exact ⟨fun hn hm => balanced_three_reserve_obstruction hn hm,fun hm hi => balanced_two_reserved_obstruction hm hi⟩
