import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.IsRainbowPartitionFree
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# anti_ramsey_partition_sharp_five

Topic: combinatorics   Node: edba089171c8

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 5. Direct proof by counting minimum representatives.

For r = 5 the number of colours in a rainbow-partition-free colouring is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARSmall
open Finset
variable {r c : ℕ}

structure Data (r c : ℕ) where
  hr : 5 ≤ r
  f : Finset (Fin r) → Fin c
  R : Fin c → Finset (Fin r)
  rank : ∀ i, (R i).Nonempty ∧ (R i).card ≤ r / 2 ∧ f (R i) = i
  least : ∀ S : Finset (Fin r), S.Nonempty → S ≠ univ → (R (f S)).card ≤ S.card
  flip : ∀ S, f Sᶜ = f S
  tri : ∀ A B : Finset (Fin r), A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B ≠ univ → f A = f B ∨ f (A ∪ B) = f A ∨ f (A ∪ B) = f B

namespace Data

def vertex (d : Data r c) (x : Fin r) := d.f {x}
def layer (d : Data r c) (t : ℕ) :=
  ((univ : Finset (Fin c)).filter fun i => (d.R i).card = t).image d.R

lemma at_layer (d : Data r c) {A : Finset (Fin r)} {t : ℕ} (ha : A ∈ d.layer t) :
    A.card = t ∧ d.R (d.f A) = A := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact ⟨(mem_filter.mp hi).2,by rw [(d.rank i).2.2]⟩

lemma lt_univ {A : Finset (Fin r)} (h : A.card < r) : A ≠ univ := by
  rintro rfl
  simp at h

lemma one (d : Data r c) (x : Fin r) : (d.R (d.vertex x)).card ≤ 1 := by
  have h := d.hr
  simpa only [vertex,card_singleton] using
    d.least {x} (singleton_nonempty x) (lt_univ (by rw [card_singleton]; omega))

lemma two (d : Data r c) {x y : Fin r} (h : x ≠ y) :
    d.vertex x = d.vertex y ∨ d.f {x,y} = d.vertex x ∨ d.f {x,y} = d.vertex y := by
  have hr := d.hr
  simpa only [vertex,singleton_union] using
    d.tri {x} {y} (singleton_nonempty x) (singleton_nonempty y) (by simp [h])
      (lt_univ (by rw [singleton_union]; exact card_le_two.trans_lt (by omega)))

lemma endpoints (d : Data r c) {A : Finset (Fin r)} (ha : A ∈ d.layer 2) :
    ∀ x ∈ A, ∀ y ∈ A, d.vertex x = d.vertex y := by
  have h := d.at_layer ha
  have ne (x) : d.f A ≠ d.vertex x := by
    intro e
    have u := d.one x
    rw [← e,h.2,h.1] at u
    omega
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp h.1
  have same := (d.two n).resolve_right (not_or.mpr ⟨ne x,ne y⟩)
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [same]

lemma inter (d : Data r c) (k : ℕ) (hk : 0 < k) (lo : r < 3*k) (hi : 2*k ≤ r) :
    (d.layer k : Set (Finset (Fin r))).Intersecting := by
  intro A hA B hB dis
  obtain ⟨ca,ra⟩ := d.at_layer hA
  obtain ⟨cb,rb⟩ := d.at_layer hB
  have ha := card_pos.mp (show 0 < A.card by omega)
  have hb := card_pos.mp (show 0 < B.card by omega)
  have ne : d.f A ≠ d.f B := by
    intro e
    have eq := ra.symm.trans ((congrArg d.R e).trans rb)
    obtain ⟨x,hx⟩ := ha
    exact disjoint_left.mp dis hx (eq ▸ hx)
  have cu : (A ∪ B).card = 2*k := by rw [card_union_of_disjoint dis,ca,cb,two_mul]
  by_cases hu : A ∪ B = univ
  · have e : Aᶜ = B := by
      ext x
      constructor
      · intro h
        exact (mem_union.mp (show x ∈ A ∪ B by rw [hu]; exact mem_univ _)).resolve_left
          (mem_compl.mp h)
      exact fun h => mem_compl.mpr (disjoint_right.mp dis h)
    exact ne ((d.flip A).symm.trans (congrArg d.f e))
  have hn := ARRep.good_compl _ ⟨ha.inl,hu⟩
  have b := d.least _ hn.1 hn.2
  rw [d.flip,card_compl,Fintype.card_fin,cu] at b
  rcases d.tri A B ha hb dis hu with e|e|e
  · exact ne e
  · rw [e,ra,ca] at b; omega
  · rw [e,rb,cb] at b; omega

lemma outside (d : Data 5 c) {A : Finset (Fin 5)} (ha : A ∈ d.layer 2) :
    (Aᶜ.image d.vertex).card ≤ 2 := by
  obtain ⟨ca,ra⟩ := d.at_layer ha
  have three : Aᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,ca]
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := card_eq_three.mp three
  have q : d.f {x,y,z} = d.f A := by rw [← e,d.flip]
  have small (v) : d.f {x,y,z} ≠ d.vertex v := by
    intro h
    have b := d.one v
    rw [← h,q,ra,ca] at b
    omega
  have a := d.tri {x} {y,z} (singleton_nonempty _) (insert_nonempty _ _)
    (by simp [hxy,hxz]) (lt_univ (by rw [singleton_union,← e,three]; decide))
  rw [singleton_union] at a
  change d.vertex x = _ ∨ _ = d.vertex x ∨ _ at a
  have m : d.vertex x = d.vertex y ∨ d.vertex x = d.vertex z ∨ d.vertex y = d.vertex z := by
    rcases d.two hyz with h|h|h
    · exact Or.inr (Or.inr h)
    · rw [h] at a
      exact Or.inl (a.resolve_right (not_or.mpr ⟨small x,small y⟩))
    rw [h] at a
    exact Or.inr (Or.inl (a.resolve_right (not_or.mpr ⟨small x,small z⟩)))
  by_contra! h
  have w : (Aᶜ.image d.vertex).card = Aᶜ.card := by
    have := card_image_le (s := Aᶜ) (f := d.vertex)
    omega
  have inj := card_image_iff.mp w
  have ix : x ∈ Aᶜ := by rw [e]; simp
  have iy : y ∈ Aᶜ := by rw [e]; simp
  have iz : z ∈ Aᶜ := by rw [e]; simp
  rcases m with h|h|h
  · exact hxy (inj ix iy h)
  · exact hxz (inj ix iz h)
  exact hyz (inj iy iz h)

lemma avoid (d : Data 5 c) (z : Fin 5) (absent : ∀ A ∈ d.layer 2, z ∉ A) :
    (d.layer 2).card ≤ 3 := by
  let U := (univ : Finset (Fin 5)).erase z
  let P := d.layer 2
  let Q := P.image fun A => U \ A
  have u : U.card = 4 := by simp [U]
  have sub (A) (h : A ∈ P) : A ⊆ U :=
    fun x hx => mem_erase.mpr ⟨fun e => absent A h (e ▸ hx),mem_univ _⟩
  have dis : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro A ha hq
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    exact d.inter 2 (by decide) (by decide) (by decide) hb ha disjoint_sdiff_self_right
  have eq : Q.card = P.card := by
    refine card_image_iff.mpr ?_
    intro A ha B hb e
    change U \ A = U \ B at e
    have same := congrArg (fun X => U \ X) e
    simpa only [Finset.sdiff_sdiff_eq_self (sub A ha),
      Finset.sdiff_sdiff_eq_self (sub B hb)] using same
  have cover : P ∪ Q ⊆ powersetCard 2 U := by
    intro A h
    rcases mem_union.mp h with h|h
    · exact mem_powersetCard.mpr ⟨sub A h,(d.at_layer h).1⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset (sub B hb),u,(d.at_layer hb).1]⟩
  have size := card_le_card cover
  rw [card_union_of_disjoint dis,eq,card_powersetCard,u,show Nat.choose 4 2 = 6 by decide] at size
  change P.card ≤ 3
  omega

lemma five (d : Data 5 c) : c ≤ 5 := by
  let S := univ.image d.vertex
  let P := d.layer 2
  have count : c ≤ S.card + P.card := by
    have cov : (univ : Finset (Fin c)) ⊆ S ∪ P.image d.f := by
      intro i _
      obtain ⟨ni,ci,fi⟩ := d.rank i
      have hi := card_pos.mpr ni
      rcases (show (d.R i).card = 1 ∨ (d.R i).card = 2 by omega) with h|h
      · obtain ⟨x,hx⟩ := card_eq_one.mp h
        exact mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,by
          change d.f {x} = i
          rw [← hx,fi]⟩)
      exact mem_union_right _ (mem_image.mpr ⟨d.R i,mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,fi⟩)
    have b := (card_le_card cov).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at b
    exact b.trans (Nat.add_le_add_left card_image_le _)
  obtain em|⟨A,ha⟩ := P.eq_empty_or_nonempty
  · have u : S.card ≤ 5 := card_image_le.trans (by simp)
    rw [em,card_empty] at count
    omega
  have inter := d.inter 2 (by decide) (by decide) (by decide)
  have ekr : P.card ≤ 4 :=
    erdos_ko_rado inter (show (P : Set (Finset (Fin 5))).Sized 2 from
      fun _ h => (d.at_layer h).1) (by decide)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [(d.at_layer ha).1]; decide)
  have same (B) (hb : B ∈ P) (y) (hy : y ∈ B) : d.vertex y = d.vertex x := by
    obtain ⟨z,hza,hzb⟩ := not_disjoint_iff.mp (inter ha hb)
    exact (d.endpoints hb y hy z hzb).trans (d.endpoints ha z hza x hx)
  have outs := d.outside ha
  have le : S ⊆ insert (d.vertex x) (Aᶜ.image d.vertex) := by
    intro i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    by_cases hy : y ∈ A
    · exact mem_insert.mpr (.inl (same A ha y hy))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_compl.mpr hy,rfl⟩))
  have u := (card_le_card le).trans (card_insert_le _ _)
  by_cases h : P.card ≤ 2
  · omega
  obtain ⟨B,hb,ne⟩ := exists_mem_ne (show 1 < P.card by omega) A
  have notsub : ¬B ⊆ A := fun h => ne (eq_of_subset_of_card_le h
    ((d.at_layer ha).1.trans (d.at_layer hb).1.symm).le)
  obtain ⟨y,hy,ny⟩ := not_subset.mp notsub
  have v : d.vertex x ∈ Aᶜ.image d.vertex :=
    mem_image.mpr ⟨y,mem_compl.mpr ny,same B hb y hy⟩
  rw [insert_eq_of_mem v] at le
  have w := card_le_card le
  by_cases all : ∀ z, d.vertex z = d.vertex x
  · have one : S.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb
      exact (all a).trans (all b).symm
    omega
  push Not at all
  obtain ⟨z,hz⟩ := all
  have fewer : P.card ≤ 3 := d.avoid z (fun T ht h => hz (same T ht z h))
  omega

end Data

lemma one_colour {m : ℕ} (hm : 3 ≤ m) : 1 ≤ rainbow_zero_sum_free_number m := by
  let p := fun _ : ℕ => (0 : Fin 1)
  have e := anti_ramsey_partition_cyclic_bound hm p (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => .inl rfl)
  have a : ((Ico 1 m).image p).Nonempty :=
    ⟨p 1,mem_image.mpr ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩,rfl⟩⟩
  exact (card_pos.mpr a).trans_le e

lemma two_colours : 2 ≤ rainbow_zero_sum_free_number 4 := by
  let p : ℕ → Fin 2 := fun a => if a = 2 then 1 else 0
  have e := anti_ramsey_partition_cyclic_bound (by decide : 3 ≤ 4) p (by
    intro a b ha hb h
    unfold p
    split_ifs <;> first | rfl | omega) (by
    intro a b d ha hb hd h
    unfold p
    split_ifs <;> simp)
  exact le_trans (by decide : 2 ≤ ((Ico 1 4).image (fun a => if a = 2 then (1 : Fin 2) else 0)).card) e

lemma reduce (hr : 5 ≤ r) (m : ℕ) (bound : ∀ {c}, Data r c → c ≤ m) :
    anti_ramsey_partition_number r ≤ m := by
  unfold anti_ramsey_partition_number
  let S := {c : ℕ | ∃ f : {s : Finset (Fin r) // s.Nonempty ∧ s ≠ univ} → Fin c,
    Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,csSup_empty]; exact Nat.zero_le _
  refine csSup_le h ?_
  rintro c ⟨f,sur,hf⟩
  obtain ⟨g,R,hR,least,flip,tri⟩ := anti_ramsey_partition_rank_data hr f sur hf
  exact bound ⟨hr,g,R,hR,least,flip,tri⟩

end ARSmall

theorem anti_ramsey_partition_sharp_five :
    anti_ramsey_partition_number 5 ≤
      (5 - 1).choose ((5 + 1) / 2) + rainbow_zero_sum_free_number ((5 + 1) / 2) := by
  have h := ARSmall.reduce (by decide : 5 ≤ 5) 5 (fun d => d.five)
  have lo := ARSmall.one_colour (by decide : 3 ≤ 3)
  change anti_ramsey_partition_number 5 ≤ 4 + rainbow_zero_sum_free_number 3
  omega
