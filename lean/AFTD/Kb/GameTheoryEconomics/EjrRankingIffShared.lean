import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_iff_shared

Topic: social_choice   Node: 1de2efb44407

Provenance: original. Related work: IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and the adjacent sizes in arXiv:2302.01989 Proposition 8. The all-prefix question remains open per arXiv:2612.35194 pp. 2 and 19. Experiments 96297, 96300 and 96301 disprove local funding. The following projection uses the exact quota of the original question.

Let n and m be natural numbers with n positive and A mapping the n voters to subsets of the m candidates. There exists a permutation of the candidates such that is_ejr_committee A k holds on the set of candidates whose rank is below k for every natural k at most m, if and only if EJRShared.plan A holds. This plan is a nested sequence of sets of candidates approved by at least two distinct ballot types. At each k it represents every cohesive group containing two distinct ballot types, and its size plus the sum of the remaining deficits over distinct ballot types is at most k. For a type V the deficit is the shortfall of its number of approved choices from the smaller of the size of V and the floor of k times the fraction of voters of type V, truncated at zero.
-/

namespace EJRShared
open Finset
variable {n m : ℕ}

lemma private_sum (A : Fin n → SetOf m) (W : SetOf m) :
    (publicSet A ∩ W).card + ∑ V ∈ classes A, ((V ∩ W) \ (publicSet A ∩ W)).card ≤ W.card := by
  let M := publicSet A ∩ W
  let F (V : SetOf m) := (V ∩ W) \ M
  have dis : Set.PairwiseDisjoint (classes A : Set (SetOf m)) F := by
    intro U hu V hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    refine disjoint_left.mpr ?_
    intro c ci cj
    obtain ⟨x,y⟩ := mem_sdiff.mp ci
    exact y (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,j,ne,(mem_inter.mp x).1,
      (mem_inter.mp (mem_sdiff.mp cj).1).1⟩,(mem_inter.mp x).2⟩)
  have sub : (classes A).biUnion F ⊆ W \ M := by
    intro c hc
    obtain ⟨V,_,z⟩ := mem_biUnion.mp hc
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp z).1).2,(mem_sdiff.mp z).2⟩
  change M.card + ∑ V ∈ classes A, (F V).card ≤ W.card
  rw [← card_biUnion dis]
  have le : M ⊆ W := inter_subset_right
  exact (Nat.add_le_add_left (card_le_card sub) _).trans (by
    rw [card_sdiff_of_subset le]
    have := card_le_card le
    omega)

lemma charge {A : Fin n → SetOf m} {k : ℕ} {V P W D : SetOf m}
    (sub : D ⊆ V ∩ publicSet A) (used : D ⊆ P)
    (low : min (V ∩ W).card (V ∩ publicSet A).card ≤ D.card)
    (bill : (D \ (publicSet A ∩ W)).card ≤
      (V ∩ W).card - (V ∩ publicSet A ∩ (publicSet A ∩ W)).card)
    (due : need A V k ≤ (V ∩ W).card) :
    (D \ (publicSet A ∩ W)).card + (need A V k - (V ∩ P).card) ≤
      ((V ∩ W) \ (publicSet A ∩ W)).card := by
  let M := publicSet A ∩ W
  have eq : V ∩ publicSet A ∩ M = (V ∩ W) ∩ M := by ext c; simp [M]
  have paid : D.card ≤ (V ∩ P).card := card_le_card (subset_inter (sub.trans inter_subset_left) used)
  have parts := card_sdiff_add_card_inter (V ∩ W) M
  by_cases ok : need A V k ≤ (V ∩ P).card
  · rw [show V ∩ publicSet A ∩ (publicSet A ∩ W) = (V ∩ W) ∩ M from eq] at bill
    change (D \ M).card + _ ≤ ((V ∩ W) \ M).card
    change (D \ M).card ≤ _ at bill
    omega
  have same : D = V ∩ publicSet A := eq_of_subset_of_card_le sub (by omega)
  have parts' := card_sdiff_add_card_inter D M
  have de : D ∩ M = (V ∩ W) ∩ M := by rw [same,eq]
  rw [de] at parts'
  change (D \ M).card + _ ≤ ((V ∩ W) \ M).card
  omega

end EJRShared

open EJRShared Finset

theorem ejr_ranking_iff_shared {n m : ℕ} (A : Fin n → SetOf m) (hn : 0 < n) :
    (∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k)) ↔ plan A := by
  classical
  refine ⟨?_,ejr_shared_suffices A hn⟩
  rintro ⟨σ,e⟩
  let W k := univ.filter fun c => (σ c).val < k
  let M k := publicSet A ∩ W k
  have mw : Monotone W := fun _ _ le _ h =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 le⟩
  have mm : Monotone M := fun _ _ h => inter_subset_inter_left (mw h)
  let q (V : SetOf m) (k : ℕ) := (V ∩ W k).card
  have mq (V) : Monotone (q V) := fun _ _ h => card_le_card (inter_subset_inter_left (mw h))
  choose D md slot using fun V => ejr_camp_slots (q V) (mq V) M (V ∩ publicSet A) mm
  let P k := M k ∪ (classes A).biUnion (fun V => D V k)
  have used (k) (V) (hv : V ∈ classes A) : D V k ⊆ P k :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨V,hv,h⟩)
  refine ⟨P,?_,?_⟩
  · intro j k jk
    refine union_subset_union (mm jk) ?_
    intro c hc
    obtain ⟨V,hv,d⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨V,hv,md V jk d⟩
  intro k km
  have ej : is_ejr_committee A k (W k) := e k km
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rcases mem_union.mp hc with h|h
    · exact (mem_inter.mp h).1
    obtain ⟨V,_,d⟩ := mem_biUnion.mp h
    exact (mem_inter.mp ((slot V k km).1 d)).2
  · intro l hl G coh diff
    obtain ⟨i,hg,hi⟩ := ej.2 l hl G coh
    obtain ⟨a,ga,b,gb,ne⟩ := diff
    have le : l ≤ (A i ∩ publicSet A).card := by
      apply coh.2.trans
      apply card_le_card
      intro c hc
      have app := (mem_filter.mp hc).2
      exact mem_inter.mpr ⟨app i hg,mem_filter.mpr ⟨mem_univ _,a,b,ne,app a ga,app b gb⟩⟩
    obtain ⟨sub,num,_⟩ := slot (A i) k km
    refine ⟨i,hg,((le_min hi le).trans num).trans (card_le_card (subset_inter
      (sub.trans inter_subset_left) (used k _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))))⟩
  have bill : (P k).card ≤ (M k).card + ∑ V ∈ classes A, (D V k \ M k).card :=
    EJRShared.spread
  apply le_trans (Nat.add_le_add_right bill _)
  rw [add_assoc,← sum_add_distrib]
  apply le_trans _ ((private_sum A (W k)).trans ej.1.le)
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro V hv
  obtain ⟨sub,num,fee⟩ := slot V k km
  exact charge sub (used _ _ hv) num fee (class_need hn ej V)
