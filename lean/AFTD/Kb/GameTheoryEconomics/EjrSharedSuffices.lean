import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_shared_suffices

Topic: social_choice   Node: f057bc1e0bf5

Provenance: helper lemma. IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and the adjacent sizes in arXiv:2302.01989 Proposition 8. The all-prefix question remains open per arXiv:2612.35194 pp. 2 and 19. Experiments 96297, 96300 and 96301 disprove local funding. The following projection uses the exact quota of the original question.

For a profile A with at least one voter, EJRShared.plan A implies an EJR ranking at all sizes. The plan uses only candidates shared by distinct ballot types. It meets the claims of all cohesive groups containing distinct ballots and its size plus all ballot types’ deficits from capped lower quotas fits each size k.
-/

namespace EJRShared
open Finset
variable {n m : ℕ}
abbrev SetOf (m : ℕ) := Finset (Fin m)
def classes (A : Fin n → SetOf m) := univ.image A
def voters (A : Fin n → SetOf m) (V : SetOf m) := univ.filter fun i => A i = V
def need (A : Fin n → SetOf m) (V : SetOf m) (k : ℕ) :=
  min ((voters A V).card*k/n) V.card

def publicSet (A : Fin n → SetOf m) : SetOf m :=
  univ.filter fun c => ∃ i j, A i ≠ A j ∧ c ∈ A i ∧ c ∈ A j

def mixed (A : Fin n → SetOf m) (k : ℕ) (W : SetOf m) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G : SetOf n, is_ejr_cohesive_group A k l G →
    (∃ i ∈ G, ∃ j ∈ G, A i ≠ A j) → ∃ i ∈ G, l ≤ (A i ∩ W).card

def cost (A : Fin n → SetOf m) (k : ℕ) (W : SetOf m) : ℕ :=
  W.card + ∑ V ∈ classes A, (need A V k - (V ∩ W).card)

def plan (A : Fin n → SetOf m) : Prop :=
  ∃ P : ℕ → SetOf m, Monotone P ∧ ∀ k ≤ m,
    P k ⊆ publicSet A ∧ mixed A k (P k) ∧ cost A k (P k) ≤ k

lemma class_need {A : Fin n → SetOf m} (hn : 0 < n)
    {k : ℕ} {W : SetOf m} (e : is_ejr_committee A k W) (V : SetOf m) :
    need A V k ≤ (V ∩ W).card := by
  by_cases p : 1 ≤ need A V k
  · have coh : is_ejr_cohesive_group A k (need A V k) (voters A V) := by
      refine ⟨(Nat.le_div_iff_mul_le hn).mp (min_le_left _ _),(min_le_right _ _).trans ?_⟩
      apply card_le_card
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,fun i hi => by rwa [(mem_filter.mp hi).2]⟩
    obtain ⟨i,h,v⟩ := e.2 _ p _ coh
    rwa [(mem_filter.mp h).2] at v
  omega

lemma spread {B : Finset (SetOf m)} {W : SetOf m} {D : SetOf m → SetOf m} :
    (W ∪ B.biUnion D).card ≤ W.card + ∑ V ∈ B, (D V \ W).card := by
  have sub : W ∪ B.biUnion D ⊆ W ∪ B.biUnion (fun V => D V \ W) := by
    intro c hc
    by_cases f : c ∈ W
    · exact mem_union_left _ f
    obtain ⟨V,hv,d⟩ := mem_biUnion.mp ((mem_union.mp hc).resolve_left f)
    exact mem_union_right _ (mem_biUnion.mpr ⟨V,hv,mem_sdiff.mpr ⟨d,f⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

lemma finish (A : Fin n → SetOf m) (hn : 0 < n) (ok : plan A) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  obtain ⟨P,mon,h⟩ := ok
  have mt (V) : Monotone (need A V) := by
    intro j k e
    exact min_le_min (Nat.div_le_div_right (Nat.mul_le_mul_left _ e)) le_rfl
  choose D md slot using fun V => ejr_camp_slots (need A V) (mt V) P V mon
  let U k := P k ∪ (classes A).biUnion (fun V => D V k)
  have mu : Monotone U := by
    intro j k jk
    refine union_subset_union (mon jk) ?_
    intro c hc
    obtain ⟨V,hv,d⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨V,hv,md V jk d⟩
  have sz (k) (km : k ≤ m) : (U k).card ≤ k := by
    apply le_trans _ (h k km).2.2
    exact spread.trans (Nat.add_le_add_left (sum_le_sum fun V _ => (slot V k km).2.2) _)
  have all := ejr_ranking_from_cores A (fun _ => True) U mu sz
  suffices sat : ∀ k, k ≤ m → True → ∀ l : ℕ, 1 ≤ l → ∀ G : SetOf n,
      is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ U k).card by
    simpa using all sat
  intro k km _ l hl G coh
  by_cases diff : ∃ i ∈ G, ∃ j ∈ G, A i ≠ A j
  · obtain ⟨i,hg,hi⟩ := (h k km).2.1 l hl G coh diff
    exact ⟨i,hg,hi.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
  have pos : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos hl hn).trans_le coh.1)
  obtain ⟨i,gi⟩ := card_pos.mp pos
  have sub : G ⊆ voters A (A i) := fun j gj =>
    mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun ne => diff ⟨j,gj,i,gi,ne⟩⟩
  have le : l ≤ (A i).card := coh.2.trans (card_le_card (fun _ h => (mem_filter.mp h).2 i gi))
  have due : l ≤ need A (A i) k := le_min ((Nat.le_div_iff_mul_le hn).mpr
    (coh.1.trans (Nat.mul_le_mul_right _ (card_le_card sub)))) le
  obtain ⟨inA,num,_⟩ := slot (A i) k km
  refine ⟨i,gi,((le_min due le).trans num).trans (card_le_card ?_)⟩
  intro c hc
  exact mem_inter.mpr ⟨inA hc,mem_union_right _ (mem_biUnion.mpr
    ⟨A i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hc⟩)⟩
end EJRShared

open EJRShared Finset

theorem ejr_shared_suffices {n m : ℕ} (A : Fin n → SetOf m) (hn : 0 < n)
    (ok : plan A) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  exact EJRShared.finish A hn ok
