import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedDeletionSlots
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# balanced_deletion_exchange_barrier

Topic: fair_division   Node: 6f1641ef7c9d

Provenance: original. Related work: OP-3985, IN-3145. Obstruction to the proposed nondecreasing matching repair for arXiv:2612.29275 §7. Experiments 85731, 85742, 85747, 85783. This addresses the repair strategy only. The identical-valuation existence result is already known from Theorem 2.

Let n≥4 and 3≤r≤n. Consider a complete balanced allocation σ of m items with every bundle of size at least k+1, and a designated slot a of size r or r+1. There is a set R of r items in a and a single valuation v on item subsets taking only 0,1,2 with v(empty)=0, monotone if k=r. Give this valuation to every agent. Exactly n−1 slots in σ are acceptable to agent a under the EF[1,1] deletion test. In every balanced allocation τ with all sizes at least k+1, if R occupies a single slot then fewer than n slots are acceptable to a. If R occupies strictly between 1 and r slots, precisely those occupied slots are acceptable to a. Yet there exists a complete balanced allocation preserving all the original slot sizes in which every slot is acceptable to every agent.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
open Finset
namespace BBarrier
variable {m n : ℕ}

lemma mem {σ : Fin m → Fin n} {x : Fin m} {i : Fin n} :
    x ∈ bundle_of σ i ↔ σ x = i := by simp [bundle_of]

lemma hit {σ : Fin m → Fin n} {i : Fin n} {S : Finset (Fin m)} :
    i ∈ S.image σ ↔ (bundle_of σ i ∩ S).Nonempty := by
  simp only [mem_image,Finset.Nonempty,mem_inter,mem,and_comm]

lemma singleton {σ : Fin m → Fin n} {R : Finset (Fin m)} {a}
    (sub : R ⊆ bundle_of σ a) (nr : R.Nonempty) : R.image σ = {a} := by
  ext i
  rw [mem_singleton]
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem.mp (sub hx)
  rintro rfl
  obtain ⟨x,hx⟩ := nr
  exact mem_image.mpr ⟨x,hx,mem.mp (sub hx)⟩

noncomputable def score (R H : Finset (Fin m)) (k : ℕ) (S : Finset (Fin m)) : ℝ :=
  if (S ∩ R).Nonempty ∧ k ≤ S.card ∧ S ≠ R then 2
  else if (S ∩ (R ∪ H)).Nonempty then 1 else 0

variable (R H : Finset (Fin m)) (k : ℕ)
lemma two (S : Finset (Fin m)) : score R H k S ≤ 2 := by
  unfold score
  split_ifs <;> norm_num

lemma zero {S : Finset (Fin m)} (h : ¬ (S ∩ (R ∪ H)).Nonempty) :
    score R H k S = 0 := by
  have h' : ¬ (S ∩ R).Nonempty := fun ⟨x,hx⟩ =>
    h ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩⟩
  simp [score,h,h']

lemma paid {S : Finset (Fin m)} (h : (S ∩ (R ∪ H)).Nonempty) :
    1 ≤ score R H k S := by
  unfold score
  rw [if_pos h]
  split <;> norm_num

lemma rising (eq : k = R.card) : is_monotone_valuation (score R H k) := by
  refine ⟨by simp [score],fun S T st => ?_⟩
  have lift (X : Finset (Fin m)) (z : (S ∩ X).Nonempty) :
      (T ∩ X).Nonempty := z.mono (inter_subset_inter_right st)
  by_cases b : (S ∩ R).Nonempty ∧ k ≤ S.card ∧ S ≠ R
  · have t : T ≠ R := by
      rintro rfl
      exact b.2.2 (eq_of_subset_of_card_le st (eq ▸ b.2.1))
    have c : (T ∩ R).Nonempty ∧ k ≤ T.card ∧ T ≠ R :=
      ⟨lift R b.1,b.2.1.trans (card_le_card st),t⟩
    simp [score,b,c]
  rw [score,if_neg b]
  split
  next h => exact paid R H k (lift _ h)
  unfold score
  split_ifs <;> norm_num

lemma visible (σ : Fin m → Fin n) (nr : 3 ≤ R.card) {a}
    (sub : R ⊆ bundle_of σ a) (sz : (bundle_of σ a).card ≤ R.card + 1)
    (i : Fin n) :
    balanced_deletion_slots (fun _ => score R H k) σ i = (R ∪ H).image σ := by
  classical
  ext j
  simp only [balanced_deletion_slots,mem_filter,mem_univ,true_and,hit]
  constructor
  · intro good
    obtain ⟨X,_,Y,_,_,y,z⟩ := good a
    have h : ((bundle_of σ a \ Y) ∩ (R ∪ H)).Nonempty := by
      obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card (show Y.card < R.card by omega)
      exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨sub hx,hy⟩,mem_union_left _ hx⟩⟩
    by_contra bad
    have o := (paid R H k h).trans z
    have b : ¬ ((bundle_of σ j \ X) ∩ (R ∪ H)).Nonempty :=
      fun ⟨x,hx⟩ => bad ⟨x,mem_inter.mpr
        ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩⟩
    rw [zero R H k b] at o
    norm_num at o
  intro good t
  have hi := paid R H k good
  by_cases ta : t = a
  · subst t
    have le : (bundle_of σ a \ R).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card sub
      omega
    refine ⟨∅,empty_subset _,_,sdiff_subset,by simp,le,?_⟩
    rw [Finset.sdiff_sdiff_eq_self sub,sdiff_empty]
    exact le_trans (by rw [score,if_neg (fun h => h.2.2 rfl)]; split <;> norm_num : score R H k R ≤ 1) hi
  have no : ¬ (bundle_of σ t ∩ R).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact ta ((mem.mp u).symm.trans (mem.mp (sub v)))
  refine ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,?_⟩
  rw [sdiff_empty,sdiff_empty]
  apply le_trans _ hi
  rw [score,if_neg (fun h => no h.1)]
  split <;> norm_num


lemma split (σ : Fin m → Fin n) (sz : ∀ i, k + 1 ≤ (bundle_of σ i).card)
    (nr : 3 ≤ R.card) (gt : 1 < (R.image σ).card) (lt : (R.image σ).card < R.card)
    (i : Fin n) :
    balanced_deletion_slots (fun _ => score R H k) σ i = R.image σ := by
  classical
  have no (j) : ¬R ⊆ bundle_of σ j := by
    intro h
    have e := singleton h (card_pos.mp (show 0 < R.card by omega))
    rw [e,card_singleton] at gt
    omega
  have heavy (j) (Y : Finset (Fin m)) (sub : Y ⊆ bundle_of σ j) (y : Y.card ≤ 1)
      (mk : ((bundle_of σ j \ Y) ∩ R).Nonempty) :
      score R H k (bundle_of σ j \ Y) = 2 := by
    have b := sz j
    have s := card_sdiff_add_card_eq_card sub
    have ne : bundle_of σ j \ Y ≠ R := fun e => no j (e ▸ sdiff_subset)
    exact if_pos ⟨mk,by omega,ne⟩
  have mis : ¬Set.InjOn σ (R : Set (Fin m)) := fun h =>
    lt.ne (card_image_of_injOn h)
  unfold Set.InjOn at mis
  push Not at mis
  obtain ⟨x,hx,y,hy,eq,ne⟩ := mis
  change x ∈ R at hx
  change y ∈ R at hy
  ext j
  simp only [balanced_deletion_slots,mem_filter,mem_univ,true_and]
  constructor
  · intro ok
    obtain ⟨X,_,Y,sub,_,sy,c⟩ := ok (σ y)
    have mark : ((bundle_of σ (σ y) \ Y) ∩ R).Nonempty := by
      by_cases h : x ∈ Y
      · have yy : y ∉ Y := fun hy' => (not_lt_of_ge sy)
          (one_lt_card_iff.mpr ⟨x,y,h,hy',ne⟩)
        exact ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem.mpr rfl,yy⟩,hy⟩⟩
      exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem.mpr eq,h⟩,hx⟩⟩
    rw [heavy _ _ sub sy mark] at c
    by_contra h
    have z : ¬ ((bundle_of σ j \ X) ∩ R).Nonempty :=
      fun ⟨a,ha⟩ => h (mem_image.mpr ⟨a,(mem_inter.mp ha).2,
        mem.mp (mem_sdiff.mp (mem_inter.mp ha).1).1⟩)
    rw [score,if_neg (fun t => z t.1)] at c
    split at c <;> norm_num at c
  intro ok a
  refine ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,?_⟩
  rw [heavy j ∅ (empty_subset _) (by simp) (by rw [sdiff_empty]; exact hit.mp ok)]
  exact two _ _ _ _

lemma full (σ : Fin m → Fin n) (cov : (R ∪ H).image σ = univ)
    (inj : Set.InjOn σ (R : Set (Fin m))) (i : Fin n) :
    balanced_deletion_slots (fun _ => score R H k) σ i = univ := by
  classical
  apply eq_univ_of_forall
  intro j
  have yes : j ∈ (R ∪ H).image σ := cov.symm ▸ mem_univ j
  simp only [balanced_deletion_slots,mem_filter,mem_univ,true_and]
  intro a
  let Y := bundle_of σ a ∩ R
  have le : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact inj (mem_inter.mp hx).2 (mem_inter.mp hy).2
      ((mem.mp (mem_inter.mp hx).1).trans (mem.mp (mem_inter.mp hy).1).symm)
  have miss : ¬((bundle_of σ a \ Y) ∩ R).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨z,r⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp z).2 (mem_inter.mpr ⟨(mem_sdiff.mp z).1,r⟩)
  refine ⟨∅,empty_subset _,Y,inter_subset_left,by simp,le,?_⟩
  rw [sdiff_empty]
  apply le_trans _ (paid R H k (hit.mp yes))
  rw [score,if_neg (fun h => miss h.1)]
  split <;> norm_num

lemma realize {σ : Fin m → Fin n} (rep : Fin n → Fin m)
    (right : ∀ i, σ (rep i) = i) (dis : Disjoint R H)
    (nr : 3 ≤ R.card) (rn : R.card ≤ n) (hh : H.card + 2 = n) :
    ∃ τ : Fin m → Fin n, (∀ i, (bundle_of τ i).card = (bundle_of σ i).card) ∧
      ∀ i, balanced_deletion_slots (fun _ => score R H k) τ i = univ := by
  classical
  obtain ⟨K,ks,kc⟩ := exists_subset_card_eq (show n - R.card ≤ H.card by omega)
  have card : (R ∪ K).card = n := by
    rw [card_union_of_disjoint (dis.mono_right ks),kc]
    omega
  have ri : Function.Injective rep := Function.LeftInverse.injective right
  have q : (R ∪ K).card = (univ.image rep).card := by
    rw [card_image_of_injective _ ri,card_univ,Fintype.card_fin,card]
  obtain ⟨π,e⟩ := Equiv.Perm.exists_map_finset_eq _ _ q
  let τ (x) := σ (π x)
  have onto : (R ∪ K).image τ = univ := by
    apply eq_univ_of_forall
    intro i
    have z : rep i ∈ (R ∪ K).map π.toEmbedding := by
      rw [e]
      exact mem_image_of_mem rep (mem_univ i)
    obtain ⟨x,hx,ex⟩ := mem_map.mp z
    change π x = rep i at ex
    exact mem_image.mpr ⟨x,hx,by unfold τ; rw [ex,right]⟩
  have inj : Set.InjOn τ ((R ∪ K : Finset (Fin m)) : Set (Fin m)) := by
    apply card_image_iff.mp
    rw [onto,card,card_univ,Fintype.card_fin]
  have sub : (R ∪ K).image τ ⊆ (R ∪ H).image τ :=
    image_mono τ (union_subset_union (Subset.refl R) ks)
  rw [onto] at sub
  refine ⟨τ,?_,full R H k τ (eq_univ_of_forall fun x => sub (mem_univ x))
    (inj.mono (fun x hx => mem_union_left _ hx))⟩
  intro i
  exact card_equiv π (fun x => by rw [mem,mem])
end BBarrier


open BBarrier

theorem balanced_deletion_exchange_barrier {m n r k : ℕ} (hn : 4 ≤ n)
    (hr : 3 ≤ r) (rn : r ≤ n) (σ : Fin m → Fin n) (a : Fin n)
    (bal : ∀ i j, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1)
    (lb : ∀ i, k + 1 ≤ (bundle_of σ i).card)
    (lo : r ≤ (bundle_of σ a).card) (hi : (bundle_of σ a).card ≤ r+1) :
    ∃ (R : Finset (Fin m)) (v : Finset (Fin m) → ℝ),
      R ⊆ bundle_of σ a ∧ R.card = r ∧ v ∅ = 0 ∧
      (∀ S, v S = 0 ∨ v S = 1 ∨ v S = 2) ∧ (k = r → is_monotone_valuation v) ∧
      (balanced_deletion_slots (fun _ => v) σ a).card + 1 = n ∧
      (∀ τ : Fin m → Fin n, (∀ i, k + 1 ≤ (bundle_of τ i).card) →
        (∀ i j, (bundle_of τ i).card ≤ (bundle_of τ j).card + 1) →
        ((R.image τ).card = 1 → (balanced_deletion_slots (fun _ => v) τ a).card < n) ∧
        (1 < (R.image τ).card → (R.image τ).card < r →
          balanced_deletion_slots (fun _ => v) τ a = R.image τ)) ∧
      ∃ τ : Fin m → Fin n, (∀ i, (bundle_of τ i).card = (bundle_of σ i).card) ∧
        (∀ i j, (bundle_of τ i).card ≤ (bundle_of τ j).card + 1) ∧
        ∀ i, balanced_deletion_slots (fun _ => v) τ i = Finset.univ := by
  classical
  obtain ⟨R,ra,rc⟩ := exists_subset_card_eq lo
  have nr : 3 ≤ R.card := by omega
  have ne : R.Nonempty := card_pos.mp (by omega)
  have reps (i) : ∃ x, σ x = i := by
    have p := lb i
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (bundle_of σ i).card by omega)
    exact ⟨x,BBarrier.mem.mp h⟩
  choose f hf using reps
  have fi : Function.Injective f := Function.LeftInverse.injective hf
  obtain ⟨J,js,jc⟩ := exists_subset_card_eq (show n - 2 ≤ (Finset.univ.erase a).card by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega)
  let H := J.image f
  have hc : H.card + 2 = n := by
    unfold H
    rw [card_image_of_injective _ fi,jc]
    omega
  have ja : a ∉ J := fun h => (mem_erase.mp (js h)).1 rfl
  have dis : Disjoint R H := by
    apply disjoint_left.mpr
    intro x rx hx
    obtain ⟨i,ij,rfl⟩ := mem_image.mp hx
    have ia := (hf i).symm.trans (BBarrier.mem.mp (ra rx))
    exact ja (ia ▸ ij)
  refine ⟨R,score R H k,ra,rc,by simp [score],?_,?_,?_,?_,?_⟩
  · intro S
    unfold score
    split_ifs <;> simp
  · exact fun h => rising R H k (h.trans rc.symm)
  · have hj : H.image σ = J := by
      unfold H
      rw [image_image]
      simp [Function.comp_def,hf]
    rw [visible R H k σ nr ra (by omega),image_union,BBarrier.singleton ra ne,hj,
      singleton_union,card_insert_of_notMem ja,jc]
    omega
  · intro τ hτ _
    constructor
    · intro h
      obtain ⟨b,eb⟩ := card_eq_one.mp h
      have rb : R ⊆ bundle_of τ b := by
        intro x hx
        exact BBarrier.mem.mpr (mem_singleton.mp (eb ▸ mem_image_of_mem τ hx))
      have sub : balanced_deletion_slots (fun _ => score R H k) τ a ⊆ (R ∪ H).image τ := by
        intro i good
        by_contra bad
        simp only [balanced_deletion_slots,mem_filter,mem_univ,true_and] at good
        obtain ⟨X,_,Y,_,_,sy,z⟩ := good b
        obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card (show Y.card < R.card by omega)
        have non : ((bundle_of τ b \ Y) ∩ (R ∪ H)).Nonempty :=
          ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨rb hx,hy⟩,mem_union_left _ hx⟩⟩
        have q := (paid R H k non).trans z
        have miss : ¬ ((bundle_of τ i \ X) ∩ (R ∪ H)).Nonempty :=
          fun ⟨y,t⟩ => bad (mem_image.mpr ⟨y,(mem_inter.mp t).2,
            BBarrier.mem.mp (mem_sdiff.mp (mem_inter.mp t).1).1⟩)
        rw [BBarrier.zero R H k miss] at q
        norm_num at q
      rw [image_union] at sub
      have z := (card_le_card sub).trans (card_union_le _ _)
      have le : (H.image τ).card ≤ H.card := card_image_le
      omega
    · exact fun gt lt => BBarrier.split R H k τ hτ nr gt (lt.trans_eq rc.symm) a
  obtain ⟨τ,sz,done⟩ := realize R H k f hf dis nr (by omega) hc
  exact ⟨τ,sz,fun i j => by rw [sz,sz]; exact bal i j,done⟩
