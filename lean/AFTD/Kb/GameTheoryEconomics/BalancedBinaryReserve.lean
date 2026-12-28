import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction

/-!
# balanced_binary_reserve

Topic: fair_division   Node: aa3f7818d05e

Provenance: original. Related work: IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3, §7. Compare Fair Division with a Secretive Agent, arXiv:1811.10859 §5.1. For balanced_ef_one_one_arbitrary_valuations_exists.

For n agents and m items, designate one agent s and give each agent an arbitrary predicate on subsets of items. There exist a complete allocation into n slots with sizes differing by at most one, and one fixed deletion Y from each slot of at most one of its items. For every choice z of a slot, a permutation assigning s to z assigns each other agent i a slot with this guarantee. There is a deletion X of at most one item in its assigned slot, such that for every slot j, if i’s predicate holds on slot j after its fixed deletion Y, then the predicate holds on the slot assigned to i after deleting X. The deletion X may depend on i and z.
-/

open Finset BDel E3130 ReserveOne

theorem balanced_binary_reserve {n m : ℕ} (s : Fin n)
    (p : Fin n → Finset (Fin m) → Prop) :
    ∃ (σ : Fin m → Fin n) (Y : Fin n → Finset (Fin m)),
      (∀ a b, (bundle_of σ a).card ≤ (bundle_of σ b).card + 1) ∧
      (∀ j, Y j ⊆ bundle_of σ j ∧ (Y j).card ≤ 1) ∧
      ∀ z : Fin n, ∃ e : Equiv.Perm (Fin n), e s = z ∧
        ∀ i, i ≠ s → ∃ X ⊆ bundle_of σ (e i), X.card ≤ 1 ∧
          ∀ j, p i (bundle_of σ j \ Y j) → p i (bundle_of σ (e i) \ X) := by
  classical
  let q (i) (C) := i ≠ s ∧ p i C
  obtain ⟨σ,B,bal,bnear,st,_⟩ := balanced_binary_strict_hall s q (by simp [q])
  refine ⟨σ,fun j => bundle_of σ j \ B j,bal,fun j => ⟨sdiff_subset,(bnear j).2⟩,fun z => ?_⟩
  let w (i) : Finset (Fin n) :=
    if i = s then univ else if active q B i then (edges q σ i).erase z else univ.erase z
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion w).card := by
    by_cases ss : s ∈ S
    · exact card_le_card (fun j _ => mem_biUnion.mpr ⟨s,ss,by simp [w]⟩)
    have ne (i) (hi : i ∈ S) : i ≠ s := fun e => ss (e ▸ hi)
    by_cases ok : ∀ i ∈ S, active q B i
    · by_cases h : S.Nonempty
      · have sub : (nb (edges q σ) S).erase z ⊆ S.biUnion w := by
          intro j hj
          obtain ⟨jz,u⟩ := mem_erase.mp hj
          obtain ⟨i,hi,ij⟩ := mem_biUnion.mp u
          exact mem_biUnion.mpr ⟨i,hi,by simp [w,ne i hi,ok i hi,jz,ij]⟩
        have ht := st S h ok
        have := card_le_card sub
        by_cases hz : z ∈ nb (edges q σ) S
        · rw [card_erase_of_mem hz] at this
          omega
        rw [erase_eq_of_notMem hz] at this
        omega
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
    push Not at ok
    obtain ⟨i,hi,h⟩ := ok
    have sub : univ.erase z ⊆ S.biUnion w :=
      fun j hj => mem_biUnion.mpr ⟨i,hi,by simpa [w,ne i hi,h] using hj⟩
    have lim : S ⊆ univ.erase s := fun a ha => mem_erase.mpr ⟨ne a ha,mem_univ _⟩
    refine le_trans (card_le_card lim) (le_trans ?_ (card_le_card sub))
    simp
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective w).mp hall
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  have mem (i) (ne : i ≠ s) : e i ≠ z ∧ (active q B i → e i ∈ edges q σ i) := by
    have h : e i ∈ w i := hg i
    by_cases a : active q B i
    · simp only [w,if_neg ne,if_pos a,mem_erase] at h
      exact ⟨h.1,fun _ => h.2⟩
    simp only [w,if_neg ne,if_neg a,mem_erase] at h
    exact ⟨h.1,fun b => (a b).elim⟩
  refine ⟨e,?_,fun i ne => ?_⟩
  · obtain ⟨i,hi⟩ := e.surjective z
    by_cases t : i = s
    · exact t ▸ hi
    exact ((mem _ t).1 hi).elim
  by_cases a : active q B i
  · obtain ⟨C,hc,_,pos⟩ := (mem_edges q).mp ((mem i ne).2 a)
    refine ⟨_,sdiff_subset,hc.2,fun _ _ => ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self hc.1]
  refine ⟨∅,empty_subset _,by simp,fun j hj => ?_⟩
  rw [Finset.sdiff_sdiff_eq_self (bnear j).1] at hj
  exact (a ⟨j,ne,hj⟩).elim
