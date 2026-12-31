import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFundedBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrPathGapIff

/-!
# ejr_funded_iff_diverse

Topic: social_choice   Node: 2d8eed356702

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

A nonempty subelectorate has a funded plan if and only if it has a nested plan obeying all the same local budgets and representing all strict claims of groups containing at least two distinct ballots.
-/

namespace EJRPaths
open Finset EJRBarrier EJRCamp
variable {n m : ℕ}

lemma add_quota {N a b k : ℕ} (h : 0 < N) :
    quota N a k + quota N b k ≤ quota N (a+b) k := by
  unfold quota
  apply (Nat.le_div_iff_mul_le h).mpr
  rw [add_mul,mul_add]
  have x := Nat.div_mul_le_self ((k+1)*a-1) N
  have y := Nat.div_mul_le_self ((k+1)*b-1) N
  omega

lemma add_same {A : Fin n → Ballot m} {S : Finset (Fin n)} (pos : 0 < S.card)
    {k : ℕ} {W D V : Ballot m} {I : Finset (Fin n)} (sub : I ⊆ S)
    (clones : ∀ i ∈ I, A i = V) (pub : paid A S k W)
    (dv : D ⊆ V) (cost : (D \ W).card ≤ quota S.card I.card k - (V ∩ W).card) :
    paid A S k (W ∪ D) := by
  intro L ls
  by_cases hit : ∃ i ∈ I, i ∈ L
  · obtain ⟨i,hi,li⟩ := hit
    apply le_trans _ (pub L ls)
    apply card_le_card
    intro a ha
    obtain ⟨wa,na⟩ := mem_sdiff.mp ha
    rcases mem_union.mp wa with w|d
    · exact mem_sdiff.mpr ⟨w,na⟩
    exact False.elim (na (mem_biUnion.mpr ⟨i,li,by rw [clones i hi]; exact dv d⟩))
  by_cases small : quota S.card I.card k ≤ (V ∩ W).card
  · rw [Nat.sub_eq_zero_of_le small] at cost
    have dw := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero cost))
    rw [union_eq_left.mpr dw]
    exact pub L ls
  have ai : (W ∪ D) \ L.biUnion A ⊆
      (W \ (L ∪ I).biUnion A) ∪ ((V ∩ W) ∪ (D \ W)) := by
    intro a ha
    obtain ⟨wa,na⟩ := mem_sdiff.mp ha
    by_cases aw : a ∈ W
    · by_cases au : a ∈ (L ∪ I).biUnion A
      · obtain ⟨i,hi,ap⟩ := mem_biUnion.mp au
        have ii := (mem_union.mp hi).resolve_left (fun l => na (mem_biUnion.mpr ⟨i,l,ap⟩))
        rw [clones i ii] at ap
        exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨ap,aw⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨aw,au⟩)
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp wa).resolve_left aw,aw⟩))
  have bn := (card_le_card ai).trans (card_union_le _ _)
  have c : ((V ∩ W) ∪ (D \ W)).card ≤ quota S.card I.card k :=
    (card_union_le _ _).trans (by omega)
  have p := pub (L ∪ I) (union_subset ls sub)
  have d : Disjoint L I := disjoint_left.mpr (fun i l j => hit ⟨i,j,l⟩)
  have h := card_le_card (union_subset ls sub)
  have eq : S.card - L.card = S.card - (L ∪ I).card + I.card := by
    rw [card_union_of_disjoint d] at h ⊢
    omega
  rw [eq]
  exact (bn.trans (Nat.add_le_add p c)).trans (add_quota pos)

def diverse (A : Fin n → Ballot m) (S : Finset (Fin n)) (k : ℕ) (W : Ballot m) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, (∃ i ∈ G, ∃ j ∈ G, A i ≠ A j) →
    l*S.card < (k+1)*G.card → l ≤ (common A G).card → ∃ i ∈ G, l ≤ (A i ∩ W).card

lemma topup {A : Fin n → Ballot m} {S : Finset (Fin n)} (pos : 0 < S.card)
    {P : ℕ → Ballot m} (mon : Monotone P) (pub : ∀ k ≤ m, paid A S k (P k))
    (B : Finset (Ballot m)) :
    ∃ R : ℕ → Ballot m, Monotone R ∧ ∀ k ≤ m, P k ⊆ R k ∧ paid A S k (R k) ∧
      ∀ V ∈ B, min (quota S.card (S.filter fun i => A i = V).card k) V.card ≤ (V ∩ R k).card := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨P,mon,fun k h => ⟨Subset.rfl,pub k h,by simp⟩⟩
  | @insert V B _ ih =>
    obtain ⟨R,mr,r⟩ := ih
    let I := S.filter fun i => A i = V
    obtain ⟨D,md,d⟩ := ejr_camp_slots (quota S.card I.card) (EJRCamp.mono _ _) R V mr
    refine ⟨fun k => R k ∪ D k,fun _ _ le => union_subset_union (mr le) (md le),?_⟩
    intro k hk
    obtain ⟨s,p,w⟩ := r k hk
    obtain ⟨a,b,c⟩ := d k hk
    refine ⟨s.trans subset_union_left,add_same pos (filter_subset _ S)
      (fun _ h => (mem_filter.mp h).2) p a c,?_⟩
    intro U hU
    rcases mem_insert.mp hU with rfl|inB
    · exact b.trans (card_le_card (subset_inter a subset_union_right))
    exact (w U inB).trans (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
end EJRPaths

open Finset EJRBarrier EJRCamp EJRPaths

theorem ejr_funded_iff_diverse {n m : ℕ} (A : Fin n → Ballot m) (S : Finset (Fin n))
    (pos : 0 < S.card) : funded A S ↔ pass m (diverse A S) (paid A S) := by
  classical
  constructor
  · rintro ⟨P,mp,p⟩
    refine ⟨P,mp,fun k h => ⟨(p k h).1,?_⟩⟩
    rintro l hl G gs ⟨i,hi,j,hj,ne⟩
    apply (p k h).2 l hl G gs
    exact one_lt_card.mpr ⟨i,hi,j,hj,fun e => ne (congrArg A e)⟩
  rintro ⟨P,mp,p⟩
  obtain ⟨R,mr,r⟩ := topup pos mp (fun k h => (p k h).1) (S.image A)
  refine ⟨R,mr,fun k hk => ⟨(r k hk).2.1,?_⟩⟩
  intro l hl G gs two due cap
  by_cases g : ∃ i ∈ G, ∃ j ∈ G, A i ≠ A j
  · obtain ⟨i,hi,ok⟩ := (p k hk).2 l hl G gs g due cap
    exact ⟨i,hi,ok.trans (card_le_card (inter_subset_inter Subset.rfl (r k hk).1))⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
  have sub : G ⊆ S.filter fun j => A j = A i := by
    intro j hj
    exact mem_filter.mpr ⟨gs hj,Classical.byContradiction fun h => g ⟨j,hj,i,hi,h⟩⟩
  have ca : common A G ⊆ A i := fun _ h => (mem_filter.mp h).2 i hi
  refine ⟨i,hi,le_trans ?_ ((r k hk).2.2 (A i) (mem_image_of_mem _ (gs hi)))⟩
  exact le_min (below pos (due.trans_le (Nat.mul_le_mul_left _ (card_le_card sub))))
    (cap.trans (card_le_card ca))
