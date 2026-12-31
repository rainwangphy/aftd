import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampReduction
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_of_funded_cores

Topic: social_choice   Node: 690c37528487

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

For a positive number of voters fix the candidate set. Suppose every nonempty subelectorate with the separation property of ejr_camp_reduction, no unanimous candidate and no candidate having just one supporter has a nested public plan covering every strict claim by two or more voters. Require at every prefix that for every voter subset X the candidates selected with all their supporters in X number at most the strict quota of X. Then every profile has an EJR ranking for all prefix lengths.
-/

namespace EJRCamp
open Finset
variable {n m : ℕ}
def funded (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  ∃ P : ℕ → Finset (Fin m), Monotone P ∧ ∀ k, k ≤ m →
    (∀ L ⊆ S, (P k \ L.biUnion A).card ≤ quota S.card (S.card - L.card) k) ∧
    ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, 2 ≤ G.card → l*S.card < (k+1)*G.card →
      l ≤ (common A G).card → ∃ i ∈ G, l ≤ (A i ∩ P k).card

lemma reserve {N a : ℕ} (pos : 0 < N) (s : a ≤ N) (k : ℕ) :
    quota N (N-a) k + a * quota N 1 k ≤ k := by
  by_cases z : a = 0
  · simpa [z] using (room (k:=k) pos (le_refl N))
  have one : quota N 1 k * N < k+1 := by
    unfold quota
    simp only [mul_one,Nat.add_sub_cancel]
    exact Nat.lt_succ_of_le (Nat.div_mul_le_self _ _)
  have p : quota N (N-a) k * N ≤ (k+1)*(N-a) :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have lt : (quota N (N-a) k + a * quota N 1 k) * N < (k+1)*N := by
    rw [add_mul,mul_assoc a]
    calc
      _ < (k+1)*(N-a) + a*(k+1) :=
        Nat.add_lt_add_of_le_of_lt p (Nat.mul_lt_mul_of_pos_left one (by omega))
      _ = _ := by rw [mul_comm a,← mul_add,Nat.sub_add_cancel s]
  by_contra! rev
  exact lt.not_ge (Nat.mul_le_mul_right _ rev)

lemma finish {S : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (pos : 0 < S.card) (money : funded A S) : ready A S := by
  classical
  obtain ⟨P,mp,ok⟩ := money
  let q := quota S.card 1
  choose U mu s using fun i => ejr_camp_slots q (mono _ _) P (A i) mp
  let V k := P k ∪ S.biUnion (fun i => U i k)
  refine ⟨V,fun _ _ h => union_subset_union (mp h) ?_,?_⟩
  · intro c hc
    obtain ⟨i,si,ci⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨i,si,mu i h ci⟩
  intro k km
  obtain ⟨money',rep⟩ := ok k km
  constructor
  · let L := S.filter fun i => ¬ U i k ⊆ P k
    let F := fun i => (A i ∩ P k) ∪ (U i k \ P k)
    have ls : L ⊆ S := filter_subset _ _
    have piece (i) (il : i ∈ L) : (F i).card ≤ q k := by
      have b := (s i k km).2.2
      have gt := card_pos.mpr (sdiff_nonempty.mpr (mem_filter.mp il).2)
      exact (card_union_le _ _).trans (by omega)
    have cover : V k ⊆ (P k \ L.biUnion A) ∪ L.biUnion F := by
      intro c h
      by_cases cp : c ∈ P k
      · by_cases ca : c ∈ L.biUnion A
        · obtain ⟨i,il,ci⟩ := mem_biUnion.mp ca
          exact mem_union_right _ (mem_biUnion.mpr ⟨i,il,mem_union_left _ (mem_inter.mpr ⟨ci,cp⟩)⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨cp,ca⟩)
      obtain ⟨i,si,ci⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left cp)
      have il : i ∈ L := mem_filter.mpr ⟨si,fun sub => cp (sub ci)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,il,mem_union_right _ (mem_sdiff.mpr ⟨ci,cp⟩)⟩)
    have cost : (L.biUnion F).card ≤ L.card * q k := by
      refine card_biUnion_le.trans ((sum_le_sum piece).trans ?_)
      simp
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (money' L ls) cost).trans (reserve pos (card_le_card ls) k)))
  intro l hl G gs due many
  by_cases large : 2 ≤ G.card
  · obtain ⟨i,gi,h⟩ := rep l hl G gs large due many
    exact ⟨i,gi,h.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
  have pg : 0 < G.card := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) due)
  obtain ⟨i,gi⟩ := card_pos.mp pg
  have eq : G.card = 1 := by omega
  rw [eq] at due
  have bound : l ≤ (A i).card := many.trans
    (card_le_card (fun _ h => (mem_filter.mp h).2 i gi))
  obtain ⟨us,siz,_⟩ := s i k km
  refine ⟨i,gi,((le_min (below pos due) bound).trans siz).trans (card_le_card ?_)⟩
  exact fun c h => mem_inter.mpr ⟨us h,mem_union_right _ (mem_biUnion.mpr ⟨i,gs gi,h⟩)⟩
end EJRCamp
open Finset EJRCamp
set_option maxHeartbeats 900000

theorem ejr_ranking_of_funded_cores {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (core : ∀ S : Finset (Fin n), 0 < S.card → ∀ B : Fin n → Finset (Fin m),
      common B S = ∅ → separated B S →
      (∀ i ∈ S, ∀ c ∈ B i, ∃ j ∈ S, j ≠ i ∧ c ∈ B j) → funded B S) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  suffices h : ready A univ by
    obtain ⟨U,mu,v⟩ := h
    have z := ejr_ranking_from_cores A (fun _ => True) U mu (fun k hk => (v k hk).1)
    suffices q : ∀ k, k ≤ m → True → ∀ l, 1 ≤ l → ∀ G : Finset (Fin n),
        is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ U k).card by
      simpa using z q
    intro k km _ l hl G cl
    have due := cl.1
    have pg : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos hl hn).trans_le due)
    have lt : l*n < (k+1)*G.card := by rw [add_mul,one_mul,mul_comm k]; omega
    exact (v k km).2 l hl G (subset_univ _) (by simpa using lt) cl.2
  refine ejr_camp_reduction ?_ univ (by simpa using hn) A
  intro S pos F empty sep
  let B := fun i => (F i).filter fun c => ∃ j ∈ S, j ≠ i ∧ c ∈ F j
  have sub (i) : B i ⊆ F i := filter_subset _ _
  have hits {i j : Fin n} {c : Fin m} (si : i ∈ S) (sj : j ∈ S)
      (ne : i ≠ j) (ci : c ∈ F i) (cj : c ∈ F j) : c ∈ B i ∩ B j :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨ci,j,sj,Ne.symm ne,cj⟩,mem_filter.mpr ⟨cj,i,si,ne,ci⟩⟩
  have eq (i j) (si : i ∈ S) (sj : j ∈ S) (same : F i = F j) : B i = B j := by
    by_cases ne : i = j
    · rw [ne]
    ext c
    constructor
    · intro h
      exact (mem_inter.mp (hits si sj ne (sub i h) (same ▸ sub i h))).2
    intro h
    exact (mem_inter.mp (hits si sj ne (same.symm ▸ sub j h) (sub j h))).1
  have none : common B S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro c h
    have z : c ∈ common F S := mem_filter.mpr ⟨mem_univ _,fun i si =>
      sub i ((mem_filter.mp h).2 i si)⟩
    simp [empty] at z
  have prime : separated B S := by
    rintro X xs ⟨i,ix,j,jx,diff⟩
    obtain ⟨p,xp,q,xq,v,sv,vx,c,inc,miss⟩ :=
      sep X xs ⟨i,ix,j,jx,fun h => diff (eq i j (xs.1 ix) (xs.1 jx) h)⟩
    obtain ⟨cp,cv⟩ := mem_inter.mp inc
    exact ⟨p,xp,q,xq,v,sv,vx,c,hits (xs.1 xp) sv (fun e => vx (e ▸ xp)) cp cv,fun h =>
      miss (sub q h)⟩
  have shared (i) (si : i ∈ S) (c) (h : c ∈ B i) : ∃ j ∈ S, j ≠ i ∧ c ∈ B j := by
    obtain ⟨ci,j,sj,ne,cj⟩ := mem_filter.mp h
    exact ⟨j,sj,ne,(mem_inter.mp (hits sj si ne cj ci)).1⟩
  obtain ⟨P,mp,ok⟩ := core S pos B none prime shared
  refine EJRCamp.finish pos ⟨P,mp,?_⟩
  intro k km
  obtain ⟨cost,rep⟩ := ok k km
  constructor
  · intro L ls
    apply le_trans _ (cost L ls)
    apply card_le_card
    intro c hc
    obtain ⟨cp,a⟩ := mem_sdiff.mp hc
    refine mem_sdiff.mpr ⟨cp,fun u => ?_⟩
    obtain ⟨i,il,ci⟩ := mem_biUnion.mp u
    exact a (mem_biUnion.mpr ⟨i,il,sub i ci⟩)
  intro l hl G gs g2 due many
  have cs : common F G ⊆ common B G := by
    intro c h
    have a := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,fun i gi => ?_⟩
    obtain ⟨j,gj,ne⟩ := exists_mem_ne g2 i
    exact (mem_inter.mp (hits (gs gj) (gs gi) ne (a j gj) (a i gi))).2
  obtain ⟨i,gi,rep'⟩ := rep l hl G gs g2 due (many.trans (card_le_card cs))
  exact ⟨i,gi,rep'.trans (card_le_card (inter_subset_inter (sub i) Subset.rfl))⟩
