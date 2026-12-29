import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionFiniteCut
import AFTD.Kb.Tcs.AntiRamseyPartitionFinitePenultimate
import AFTD.Kb.Tcs.AntiRamseyPartitionFiniteDeficit
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromSixteen
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionShadowBound
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive

/-!
# anti_ramsey_partition_sharp_odd_middle

Topic: combinatorics   Node: df8c1732b127

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 11, r = 13 and r = 15. Uses direct trace and packing estimates after the circular-prefix charge of Section 4.1.

For r = 11, r = 13 and r = 15 the maximum number of colours in a rainbow-partition-free colouring of the nonempty proper subsets of an r-element set is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ARSmall.Data
variable {c : ℕ}

lemma initial11 (d : Data 11 c) (large : 212 < c) : 149 ≤ (d.layer 5).card := by
  have b : Nat.choose (11-1) (11-11/2) = 210 := by
    rw [← ARRate.ch_eq (by decide : 11-11/2 ≤ 11-1)]
    decide +kernel
  have h := anti_ramsey_partition_finite_deficit d (Or.inl rfl) (by rw [b];exact large)
  rw [b] at h
  change 210 - (d.layer 5).card ≤ 61 at h
  omega

lemma initial13 (d : Data 13 c) (large : 794 < c) : 715 ≤ (d.layer 6).card := by
  have b : Nat.choose (13-1) (13-13/2) = 792 := by
    rw [← ARRate.ch_eq (by decide : 13-13/2 ≤ 13-1)]
    decide +kernel
  have h := anti_ramsey_partition_finite_deficit d (Or.inr (.inl rfl)) (by rw [b];exact large)
  rw [b] at h
  change 792 - (d.layer 6).card ≤ 77 at h
  omega

lemma initial15 (d : Data 15 c) (large : 3005 < c) : 2881 ≤ (d.layer 7).card := by
  have b : Nat.choose (15-1) (15-15/2) = 3003 := by
    rw [← ARRate.ch_eq (by decide : 15-15/2 ≤ 15-1)]
    decide +kernel
  have h := anti_ramsey_partition_finite_deficit d (Or.inr (.inr rfl)) (by rw [b];exact large)
  rw [b] at h
  change 3003 - (d.layer 7).card ≤ 122 at h
  omega

end ARSmall.Data

namespace ARSmall.Data
open Finset
open scoped FinsetFamily
variable {r c k h n t u : ℕ}

-- Pass to complementary families to apply the iterated lower shadow bound.
lemma odd_up_bound {F : Finset (Block r)} (sz : (F : Set (Block r)).Sized h)
    (hr : h ≤ r) (hc : n ≤ F.card) (i : ℕ) :
    ARShadow.shIter r n (r-h) i ≤ (∂⁺^[i] F).card := by
  have cs : (Fᶜˢ : Set (Block r)).Sized (r-h) := by
    intro A ha
    have a := sz (mem_compls.mp ha)
    rw [card_compl,Fintype.card_fin] at a
    have b := card_le_univ A
    rw [Fintype.card_fin] at b
    omega
  have eq : ∂^[i] Fᶜˢ = (∂⁺^[i] F)ᶜˢ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,shadow_compls,Function.iterate_succ_apply']
  have b := anti_ramsey_partition_shadow_bound i cs (show n ≤ (Fᶜˢ).card by
    rw [card_compls]; exact hc)
  rwa [eq,card_compls] at b

lemma odd_extensions {A : Block r} (ca : A.card = h) (_hk : h ≤ k) :
    (r-h).choose (k-h) ≤ (∂⁺^[k-h] ({A} : Finset (Block r))).card := by
  let P := powersetCard (k-h) Aᶜ
  have out {X : Block r} (hx : X ∈ P) : Disjoint X A :=
    subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp hx).1
  have undo {X : Block r} (hx : X ∈ P) : (A ∪ X) \ A = X := by
    ext z
    rw [mem_sdiff,mem_union]
    exact ⟨fun q => q.1.resolve_left q.2,fun m => ⟨.inr m,disjoint_left.mp (out hx) m⟩⟩
  have eq : P.card = (r-h).choose (k-h) := by
    rw [show P = powersetCard (k-h) Aᶜ by rfl,card_powersetCard,card_compl,
      Fintype.card_fin,ca]
  rw [← eq]
  apply card_le_card_of_injOn (fun X => A ∪ X)
  · intro X hx
    exact mem_upShadow_iterate_iff_exists_mem_card_add.mpr
      ⟨A,mem_singleton_self _,subset_union_left,
        by rw [card_union_of_disjoint (out hx).symm,(mem_powersetCard.mp hx).2]⟩
  intro X hx Y hy e
  change A ∪ X = A ∪ Y at e
  rw [← undo hx,e,undo hy]

-- If an extension of an h-set of rank h misses a chosen k-set, its
-- complement there provides a disjoint h-set of the very same colour.
-- Every such exception is obtained by erasing one of the h new points.
lemma odd_partner (d : Data r c) (hr : r = 2*k+1) (mid : k+1 = 2*h) (lo : h < k)
    {A S : Block r} (ca : A.card = h) (ra : (d.R (d.f A)).card = h)
    (cs : S.card = k) (sub : A ⊆ S) (bad : S ∉ d.holes k) :
    ∃ B ∈ d.uncovered k h, Disjoint A B ∧ d.R (d.f B) = d.R (d.f A) ∧
      ∃ x ∈ B, A ∪ B.erase x = S := by
  have na := card_pos.mp (show 0 < A.card by omega)
  have no : S ∉ d.layer k := by
    intro hs
    exact d.not_sub_of_rank (by omega) na hs
      (fun e => by rw [e] at ra; omega) (by omega) sub
  have ex : ∃ T ∈ d.layer k, Disjoint S T := by
    by_contra! q
    exact bad (d.mem_holes.mpr ⟨cs,no,q⟩)
  obtain ⟨T,ht,dj⟩ := ex
  obtain ⟨ct,rt⟩ := d.at_layer ht
  have st : S ⊆ Tᶜ := subset_compl_iff_disjoint_right.mpr dj
  have atc := sub.trans st
  have ctc : Tᶜ.card = k+1 := by rw [card_compl,Fintype.card_fin,ct]; omega
  let B := Tᶜ \ A
  have cb : B.card = h := by
    rw [show B = Tᶜ \ A by rfl,card_sdiff_of_subset atc,ctc,ca]
    omega
  have nb := card_pos.mp (show 0 < B.card by omega)
  have ab : Disjoint A B := disjoint_sdiff_self_right
  have eq : A ∪ B = Tᶜ := union_sdiff_of_subset atc
  have col := d.tri A B na nb ab (by rw [eq]; exact lt_univ (by omega))
  rw [eq,d.flip] at col
  have same : d.R (d.f B) = d.R (d.f A) := by
    rcases col with e|e|e
    · rw [e]
    · rw [← e,rt] at ra
      omega
    have l := d.least B nb (lt_univ (by omega))
    rw [← e,rt] at l
    omega
  refine ⟨B,(d.mem_uncovered lo.le).mpr ⟨cb,?_⟩,ab,same,?_⟩
  · intro W hw
    exact d.not_sub_of_rank (by omega) nb hw
      (fun e => by have l := (d.at_layer hw).1; rw [← e,same,ra] at l; omega)
      (by rw [same,ra]; omega)
  have gap : (Tᶜ \ S).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset st,ctc,cs]
    omega
  obtain ⟨x,hx⟩ := gap
  obtain ⟨inT,out⟩ := mem_sdiff.mp hx
  have xb : x ∈ B := mem_sdiff.mpr ⟨inT,fun a => out (sub a)⟩
  refine ⟨x,xb,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    by_cases ay : y ∈ A
    · exact mem_union_left _ ay
    exact mem_union_right _ (mem_erase.mpr ⟨fun e => out (e ▸ hy),
      mem_sdiff.mpr ⟨st hy,ay⟩⟩)
  rw [card_union_of_disjoint (ab.mono_right (erase_subset _ _)),
    card_erase_of_mem xb,cb,ca,cs]
  omega

def odd_losses (L : Finset (Block r)) (g : Block r → Block r) :=
  L.biUnion fun B => B.image fun x => g B ∪ B.erase x

lemma odd_losses_card {L : Finset (Block r)} (sz : (L : Set (Block r)).Sized h)
    (g : Block r → Block r) : (odd_losses L g).card ≤ L.card*h := by
  unfold odd_losses
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _B ∈ L, h := sum_le_sum fun B hb => card_image_le.trans (sz hb).le
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]

def odd_class (d : Data r c) (k h : ℕ) (A : Block r) :=
  (d.uncovered k h).filter fun B => d.R (d.f B) = A

lemma odd_class_self (d : Data r c) (hr : r = 2*k+1) (mid : k+1 = 2*h) (lo : h < k)
    {A : Block r} (ha : A ∈ d.layer h) : A ∈ d.odd_class k h A := by
  obtain ⟨ca,ra⟩ := d.at_layer ha
  refine mem_filter.mpr ⟨(d.mem_uncovered lo.le).mpr ⟨ca,?_⟩,ra⟩
  intro W hw
  exact d.not_sub_of_rank (by omega) (card_pos.mp (by omega)) hw
    (fun e => by have l := (d.at_layer hw).1; rw [← e,ra,ca] at l; omega)
    (by rw [ra,ca]; omega)

-- All extensions outside the holes are charged against other members of
-- the class. This applies to every class member, including unchosen ones.
lemma odd_class_extensions (d : Data r c) (hr : r = 2*k+1) (mid : k+1 = 2*h) (lo : h < k)
    {A X : Block r} (ha : A ∈ d.layer h) (hx : X ∈ d.odd_class k h A) :
    ∂⁺^[k-h] ({X} : Finset (Block r)) ⊆
      d.holes k ∪ odd_losses ((d.odd_class k h A).erase X) (fun _ => X) := by
  obtain ⟨ux,rx⟩ := mem_filter.mp hx
  have cx := ((d.mem_uncovered lo.le).mp ux).1
  intro S hs
  obtain ⟨Y,hy,sub,cs⟩ := mem_upShadow_iterate_iff_exists_mem_card_add.mp hs
  have e := mem_singleton.mp hy
  subst Y
  by_cases bad : S ∈ d.holes k
  · exact mem_union_left _ bad
  obtain ⟨B,ub,dj,rb,x,xb,eq⟩ := d.odd_partner hr mid lo cx
    (by rw [rx,(d.at_layer ha).1]) (by omega) sub bad
  have ne : B ≠ X := by
    intro e
    exact disjoint_right.mp dj xb (e ▸ xb)
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨B,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ub,rb.trans rx⟩⟩,mem_image.mpr ⟨x,xb,eq⟩⟩)

lemma odd_pair_bound (d : Data r c) (hr : r = 2*k+1) (mid : k+1 = 2*h) (lo : h < k)
    {A B : Block r} (ha : A ∈ d.layer h) (hb : B ∈ d.odd_class k h A)
    (dj : Disjoint A B) :
    2 * (r-h).choose (k-h) ≤ (d.holes k).card + 2 * ((d.odd_class k h A).card-1) * h := by
  let L := d.odd_class k h A
  let V (X : Block r) := ∂⁺^[k-h] ({X} : Finset (Block r))
  let W (X : Block r) := odd_losses (L.erase X) (fun _ => X)
  have self := d.odd_class_self hr mid lo ha
  have sz (X) (hx : X ∈ L) : X.card = h :=
    ((d.mem_uncovered lo.le).mp (mem_filter.mp hx).1).1
  have ca := sz A self
  have cb := sz B hb
  have sep : Disjoint (V A) (V B) := by
    refine disjoint_left.mpr fun S sa sb => ?_
    obtain ⟨X,hx,asub,cs⟩ := mem_upShadow_iterate_iff_exists_mem_card_add.mp sa
    obtain ⟨Y,hy,bsub,_⟩ := mem_upShadow_iterate_iff_exists_mem_card_add.mp sb
    rw [mem_singleton.mp hx] at asub cs
    rw [mem_singleton.mp hy] at bsub
    have big := card_le_card (union_subset asub bsub)
    rw [card_union_of_disjoint dj] at big
    omega
  have bound (X) (hx : X ∈ L) : (W X).card ≤ (L.card-1)*h := by
    have w := odd_losses_card (L := L.erase X) (h := h)
      (fun _ m => sz _ (mem_of_mem_erase m)) (fun _ => X)
    rwa [card_erase_of_mem hx] at w
  have sub : V A ∪ V B ⊆ d.holes k ∪ (W A ∪ W B) := by
    intro S hs
    rcases mem_union.mp hs with m|m
    · rcases mem_union.mp (d.odd_class_extensions hr mid lo ha self m) with z|z
      · exact mem_union_left _ z
      exact mem_union_right _ (mem_union_left _ z)
    rcases mem_union.mp (d.odd_class_extensions hr mid lo ha hb m) with z|z
    · exact mem_union_left _ z
    exact mem_union_right _ (mem_union_right _ z)
  calc
    _ ≤ (V A ∪ V B).card := by
      rw [card_union_of_disjoint sep,two_mul]
      exact Nat.add_le_add (odd_extensions ca lo.le) (odd_extensions cb lo.le)
    _ ≤ _ := by
      have m := (card_le_card sub).trans (card_union_le _ _)
      have w := (card_union_le _ _).trans (Nat.add_le_add (bound A self) (bound B hb))
      rw [Nat.mul_assoc,two_mul]
      exact m.trans (Nat.add_le_add_left w _)

-- A colour class of size below t cannot contain a disjoint pair through
-- its representative. Every k-extension of its representative is a hole.
lemma odd_pack (d : Data r c) (hr : r = 2*k+1) (mid : k+1 = 2*h) (lo : h < k)
    {e z p : ℕ} (cap : (d.holes k).card ≤ u) (avail : (d.uncovered k h).card ≤ e)
    (threshold : u + 2*(t-2)*h < 2*(r-h).choose (k-h))
    (inv : u < ARShadow.shIter r (z+1) (r-h) (k-h))
    (test : e + z*(t-1) < (p+1)*t) : (d.layer h).card ≤ p := by
  let F := d.layer h
  let C := d.odd_class k h
  let J := F.filter fun A => (C A).card < t
  have sub : ∂⁺^[k-h] J ⊆ d.holes k := by
    intro S hs
    obtain ⟨A,aj,asub,cs⟩ := mem_upShadow_iterate_iff_exists_mem_card_add.mp hs
    obtain ⟨ha,small⟩ := mem_filter.mp aj
    obtain ⟨ca,ra⟩ := d.at_layer ha
    by_contra bad
    obtain ⟨B,ub,dj,rb,_⟩ := d.odd_partner hr mid lo ca (by rw [ra,ca]) (by omega) asub bad
    have b := d.odd_pair_bound hr mid lo ha (B := B) (mem_filter.mpr ⟨ub,rb.trans ra⟩) dj
    have m : (d.odd_class k h A).card-1 ≤ t-2 :=
      show (C A).card-1 ≤ t-2 by omega
    exact threshold.not_ge (b.trans
      (Nat.add_le_add cap (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m))))
  have light : J.card ≤ z := by
    by_contra! big
    have sz : (J : Set (Block r)).Sized h := fun _ m => (d.at_layer (mem_filter.mp m).1).1
    have b := odd_up_bound sz (by omega) (show z+1 ≤ J.card by omega) (k-h)
    exact inv.not_ge (b.trans ((card_le_card sub).trans cap))
  have total : ∑ A ∈ F, (C A).card ≤ e := by
    unfold C odd_class
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun B => d.R (d.f B))]
    exact (card_filter_le _ _).trans avail
  have cost : F.card*t ≤ e + z*(t-1) := by
    calc
      _ = ∑ _A ∈ F, t := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ A ∈ F, ((C A).card + if (C A).card < t then t-1 else 0) := by
        refine sum_le_sum fun A ha => ?_
        have pos : 0 < (C A).card := card_pos.mpr ⟨A,d.odd_class_self hr mid lo ha⟩
        split <;> omega
      _ = (∑ A ∈ F, (C A).card) + J.card*(t-1) := by
        rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Nat.add_le_add total (Nat.mul_le_mul_right _ light)
  by_contra! big
  exact test.not_ge ((Nat.mul_le_mul_right t (show p+1 ≤ F.card by exact big)).trans cost)

lemma odd_four_holes (d : Data 11 c) {A S : Block 11} (ha : A ∈ d.layer 4)
    (cs : S.card = 5) (sub : A ⊆ S) : S ∈ d.holes 5 := by
  obtain ⟨ca,ra⟩ := d.at_layer ha
  have na := card_pos.mp (show 0 < A.card by omega)
  exact d.high_hole (k := 5) rfl na (by omega) (by rw [ra,ca]; decide) sub cs

-- A joint lower bound for the number of five-sets extending a chosen
-- triple or four-set. Each uncovered unchosen triple can account for at
-- most three such five-sets outside the holes.
lemma odd_joint (d : Data 11 c) {x y : ℕ}
    (hx : x ≤ (d.layer 3).card) (hy : y ≤ (d.layer 4).card) :
    ARShadow.sh 11 (ARShadow.sh 11 x 8 + y) 7 ≤
      (d.holes 5).card + 3*((d.uncovered 5 3).card - x) := by
  let F := ∂⁺ (d.layer 3) ∪ d.layer 4
  let L := d.uncovered 5 3 \ d.layer 3
  have sz3 : (d.layer 3 : Set (Block 11)).Sized 3 := fun _ m => (d.at_layer m).1
  have sz4 : (F : Set (Block 11)).Sized 4 := by
    intro X hX
    rcases mem_union.mp hX with a|a
    · exact sz3.upShadow a
    exact (d.at_layer a).1
  have dj : Disjoint (∂⁺ (d.layer 3)) (d.layer 4) := by
    refine disjoint_left.mpr fun X hx hX => ?_
    obtain ⟨A,ha,sub⟩ := exists_subset_of_mem_upShadow hx
    obtain ⟨ca,ra⟩ := d.at_layer ha
    have cx := (d.at_layer hX).1
    exact d.not_sub_of_rank (by decide) (card_pos.mp (by omega)) hX
      (fun e => by rw [← e,ra,ca] at cx; omega) (by rw [ra,ca]; decide) sub
  have low : ARShadow.sh 11 (ARShadow.sh 11 x 8 + y) 7 ≤ (∂⁺ F).card := by
    have a : ARShadow.sh 11 x 8 ≤ (∂⁺ (d.layer 3)).card :=
      odd_up_bound sz3 (by decide) hx 1
    have b : ARShadow.sh 11 x 8 + y ≤ F.card := by
      unfold F
      rw [card_union_of_disjoint dj]
      exact Nat.add_le_add a hy
    exact odd_up_bound sz4 (by decide) b 1
  have sub : ∂⁺ F ⊆ d.holes 5 ∪ odd_losses L (fun B => d.R (d.f B)) := by
    intro S hs
    obtain ⟨X,hX,xs,cs⟩ := mem_upShadow_iff_exists_mem_card_add_one.mp hs
    rw [sz4 hX] at cs
    rcases mem_union.mp hX with m|m
    · obtain ⟨A,ha,ax⟩ := exists_subset_of_mem_upShadow m
      obtain ⟨ca,ra⟩ := d.at_layer ha
      by_cases bad : S ∈ d.holes 5
      · exact mem_union_left _ bad
      obtain ⟨B,ub,ab,rb,x,xb,eq⟩ := d.odd_partner (k := 5) (h := 3) rfl rfl (by decide)
        ca (by rw [ra,ca]) cs (ax.trans xs) bad
      have e := rb.trans ra
      have out : B ∉ d.layer 3 := by
        intro hb
        have ba := (d.at_layer hb).2.symm.trans e
        exact disjoint_right.mp ab xb (ba ▸ xb)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨B,mem_sdiff.mpr ⟨ub,out⟩,mem_image.mpr ⟨x,xb,by simp only [e,eq]⟩⟩)
    exact mem_union_left _ (d.odd_four_holes m cs xs)
  have full : d.layer 3 ⊆ d.uncovered 5 3 := by
    intro A ha
    exact (mem_filter.mp (d.odd_class_self (k := 5) (h := 3) rfl rfl (by decide) ha)).1
  have size : (L : Set (Block 11)).Sized 3 :=
    fun _ m => ((d.mem_uncovered (by decide : 3 ≤ 5)).mp (mem_sdiff.mp m).1).1
  have v : L.card ≤ (d.uncovered 5 3).card - x := by
    unfold L
    rw [card_sdiff_of_subset full]
    omega
  rw [Nat.mul_comm 3]
  exact low.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((odd_losses_card size _).trans (Nat.mul_le_mul_right _ v)) _)))


-- The first three ranks are estimated directly by the proper-trace bounds.
abbrev odd_low_test (r k n s p : ℕ) : Prop :=
  r.choose (k-1) + r.choose k < (s+2)*n ∧
  r.choose (k-2) + (r.choose (k+1-2) - ARShadow.shIter r n k (k-(k+1-2))) <
    (p+1) * (n - (r-2).choose (k-1))

lemma odd_low (d : Data r c) (hr : r = 2*k+1) (hk : 2 < k) (hn : n ≤ (d.layer k).card)
    {s p : ℕ} (test : odd_low_test r k n s p) :
    (d.layer 1).card ≤ s ∧ (d.layer 2).card ≤ p := by
  constructor
  · by_contra! h
    exact test.1.not_ge ((Nat.mul_le_mul (show s+2 ≤ (d.layer 1).card+1 by omega) hn).trans
      (d.trace_singleton_capacity hr))
  by_contra! h
  exact test.2.not_ge ((Nat.mul_le_mul (show p+1 ≤ (d.layer 2).card by omega)
    (Nat.sub_le_sub_right hn _)).trans ((d.trace_pair_capacity hr hk).trans
      (Nat.add_le_add_left (d.uncovered_bound (by omega : k+1-2 ≤ k) hn) _)))

abbrev odd_triple_test (r k n g : ℕ) : Prop :=
  r.choose (k-3) + (r.choose (k+1-3) - ARShadow.shIter r n k (k-(k+1-3))) <
    (g+1) * (n - 3 * (r-2).choose (k-1) / 2)

lemma odd_triple (d : Data r c) (hr : r = 2*k+1) (hk : 3 < k) (hn : n ≤ (d.layer k).card)
    {g : ℕ} (test : odd_triple_test r k n g) : (d.layer 3).card ≤ g := by
  by_contra! h
  exact test.not_ge ((Nat.mul_le_mul (show g+1 ≤ (d.layer 3).card by omega)
    (Nat.sub_le_sub_right hn _)).trans ((d.trace_triple_capacity hr hk).trans
      (Nat.add_le_add_left (d.uncovered_bound (by omega : k+1-3 ≤ k) hn) _)))

abbrev odd11_test (n s p u e v : ℕ) : Prop :=
  odd_low_test 11 5 n s p ∧
  Nat.choose 11 5 - n - ARShadow.sh 11 n 6 ≤ u ∧
  Nat.choose 11 3 - ARShadow.shIter 11 n 5 2 ≤ e ∧
  Nat.choose 10 6 - n < ARShadow.sh 11 (v+1) 7

lemma odd11_data (d : Data 11 c) (hn : n ≤ (d.layer 5).card) {s p e v : ℕ}
    (test : odd11_test n s p u e v) :
    c ≤ s+p+((d.layer 3).card+(d.layer 4).card)+(d.layer 5).card ∧
      (d.holes 5).card ≤ u ∧ (d.uncovered 5 3).card ≤ e ∧ (d.layer 4).card ≤ v := by
  obtain ⟨sl,pl⟩ := d.odd_low (k := 5) rfl (by decide) hn test.1
  have total := d.sum_eq (k := 5) rfl
  simp [show Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide] at total
  refine ⟨by omega,(d.holes_cap rfl hn).trans test.2.1,
    (d.uncovered_bound (by decide : 3 ≤ 5) hn).trans test.2.2.1,?_⟩
  exact anti_ramsey_partition_finite_penultimate d (k := 5) rfl (by decide) (Subset.refl _)
    (d.inter 4 (by decide) (by decide) (by decide))
    ((Nat.sub_le_sub_left hn _).trans_lt test.2.2.2)

-- If x+y>b and y≤v, split the number x of triples at i and j.
-- In each interval the two smallest possible counts already force
-- more five-sets than all holes and all exceptional extensions combined.
lemma odd11_joint_step (d : Data 11 c) (large : 212 < c) (hn : n ≤ (d.layer 5).card)
    (s p u e v b i j m : ℕ) (test :
      odd11_test n s p u e v ∧
      u + 3*(e-(b+1-v)) < ARShadow.sh 11 (ARShadow.sh 11 (b+1-v) 8 + (b+2-i)) 7 ∧
      u + 3*(e-i) < ARShadow.sh 11 (ARShadow.sh 11 i 8 + (b+2-j)) 7 ∧
      u + 3*(e-j) < ARShadow.sh 11 (ARShadow.sh 11 j 8 + 0) 7 ∧
      m+s+p+b ≤ 213) : m ≤ (d.layer 5).card := by
  obtain ⟨count,holes,miss,four⟩ := d.odd11_data hn test.1
  have joint (x y : ℕ) (hx : x ≤ (d.layer 3).card) (hy : y ≤ (d.layer 4).card) :
      ARShadow.sh 11 (ARShadow.sh 11 x 8 + y) 7 ≤ u + 3*(e-x) :=
    (d.odd_joint hx hy).trans
      (Nat.add_le_add holes (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right miss x)))
  obtain ⟨_,a,f,g,h⟩ := test
  suffices (d.layer 3).card + (d.layer 4).card ≤ b by omega
  by_contra! bad
  by_cases low : (d.layer 3).card < i
  · exact a.not_ge (joint (b+1-v) (b+2-i) (by omega) (by omega))
  by_cases med : (d.layer 3).card < j
  · exact f.not_ge (joint i (b+2-j) (by omega) (by omega))
  exact g.not_ge (joint j 0 (by omega) (by omega))

lemma odd11_pack_step (d : Data 11 c) (large : 212 < c) (hn : n ≤ (d.layer 5).card)
    (s p u e v t z q m : ℕ) (test :
      odd11_test n s p u e v ∧
      u + 2*(t-2)*3 < 2*(Nat.choose 8 2) ∧
      u < ARShadow.shIter 11 (z+1) 8 2 ∧
      e + z*(t-1) < (q+1)*t ∧ m+s+p+v+q ≤ 213) : m ≤ (d.layer 5).card := by
  obtain ⟨count,holes,miss,four⟩ := d.odd11_data hn test.1
  obtain ⟨_,a,f,g,h⟩ := test
  have three := d.odd_pack (k := 5) (h := 3) (p := q) (z := z) (t := t)
    rfl rfl (by decide) holes miss a f g
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma odd11 (d : Data 11 c) (init : 149 ≤ (d.layer 5).card) (large : 212 < c) :
    199 ≤ (d.layer 5).card := by
  have h1 := d.odd11_joint_step large init 4 14 101 61 18 43 28 41 152 (by decide +kernel)
  have h2 := d.odd11_joint_step large h1 4 12 95 60 17 41 30 30 156 (by decide +kernel)
  have h3 := d.odd11_joint_step large h2 4 11 87 60 16 39 25 36 159 (by decide +kernel)
  have h4 := d.odd11_joint_step large h3 3 10 81 60 15 37 29 29 163 (by decide +kernel)
  have h5 := d.odd11_joint_step large h4 3 8 73 56 12 31 25 25 171 (by decide +kernel)
  have h6 := d.odd11_joint_step large h5 3 7 61 55 10 27 19 27 176 (by decide +kernel)
  have h7 := d.odd11_joint_step large h6 3 6 52 54 9 25 18 25 179 (by decide +kernel)
  have h8 := d.odd11_joint_step large h7 3 6 46 54 8 23 17 18 181 (by decide +kernel)
  have h9 := d.odd11_pack_step large h8 3 5 41 54 8 4 1 14 183 (by decide +kernel)
  have h10 := d.odd11_pack_step large h9 3 5 38 53 6 4 1 14 185 (by decide +kernel)
  have h11 := d.odd11_pack_step large h10 3 5 36 53 5 5 1 11 189 (by decide +kernel)
  have h12 := d.odd11_pack_step large h11 3 4 28 53 3 6 1 9 194 (by decide +kernel)
  have h13 := d.odd11_pack_step large h12 3 4 22 53 2 7 0 7 197 (by decide +kernel)
  have h14 := d.odd11_pack_step large h13 3 4 16 50 2 8 0 6 198 (by decide +kernel)
  exact d.odd11_pack_step large h14 3 4 15 49 1 8 0 6 199 (by decide +kernel)

lemma odd13_step (d : Data 13 c) (large : 794 < c) (hn : n ≤ (d.layer 6).card)
    (s p g v m : ℕ) (test : odd_low_test 13 6 n s p ∧ odd_triple_test 13 6 n g ∧
      Nat.choose 13 6 - n - ARShadow.sh 13 n 7 < ARShadow.sh 13 (v+1) 8 ∧
      m+s+p+g+v ≤ 795) : m ≤ (d.layer 6).card := by
  obtain ⟨a,b,f,h⟩ := test
  obtain ⟨one,two⟩ := d.odd_low (k := 6) rfl (by decide) hn a
  have three := d.odd_triple (k := 6) rfl (by decide) hn b
  have high := d.high_cap (k := 6) (u := v) rfl
    ((d.holes_cap (k := 6) rfl hn).trans_lt f)
  change ∑ a ∈ Icc 4 5, (d.layer a).card ≤ v at high
  have total := d.sum_eq (k := 6) rfl
  simp [show Icc 4 5 = ({4,5} : Finset ℕ) by decide] at high
  simp [show Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide] at total
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
lemma odd13 (d : Data 13 c) (init : 715 ≤ (d.layer 6).card) (large : 794 < c) :
    765 ≤ (d.layer 6).card := by
  have h1 := d.odd13_step large init 3 5 24 35 728 (by decide +kernel)
  have h2 := d.odd13_step large h1 3 4 15 25 748 (by decide +kernel)
  exact d.odd13_step large h2 3 4 9 13 765 (by decide +kernel)

lemma odd15_step (d : Data 15 c) (large : 3005 < c) (hn : n ≤ (d.layer 7).card)
    (s p g u e t z q v m : ℕ) (test :
      odd_low_test 15 7 n s p ∧ odd_triple_test 15 7 n g ∧
      Nat.choose 15 7 - n - ARShadow.sh 15 n 8 ≤ u ∧
      Nat.choose 15 4 - ARShadow.shIter 15 n 7 3 ≤ e ∧
      u + 2*(t-2)*4 < 2 * Nat.choose 11 3 ∧
      u < ARShadow.shIter 15 (z+1) 11 3 ∧
      e + z*(t-1) < (q+1)*t ∧
      u < ARShadow.sh 15 (v+1) 9 ∧ m+s+p+g+q+v ≤ 3006) : m ≤ (d.layer 7).card := by
  obtain ⟨a,b,f,h,r₁,r₂,r₃,r₄,m0⟩ := test
  obtain ⟨one,two⟩ := d.odd_low (k := 7) rfl (by decide) hn a
  have three := d.odd_triple (k := 7) rfl (by decide) hn b
  have holes := (d.holes_cap (k := 7) rfl hn).trans f
  have miss := (d.uncovered_bound (by decide : 4 ≤ 7) hn).trans h
  have four := d.odd_pack (k := 7) (h := 4) (p := q) (z := z) (t := t)
    rfl rfl (by decide) holes miss r₁ r₂ r₃
  have high := d.high_cap (k := 7) (u := v) rfl (holes.trans_lt r₄)
  change ∑ a ∈ Icc 5 6, (d.layer a).card ≤ v at high
  have total := d.sum_eq (k := 7) rfl
  simp [show Icc 5 6 = ({5,6} : Finset ℕ) by decide] at high
  simp [show Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide] at total
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
lemma odd15 (d : Data 15 c) (init : 2881 ≤ (d.layer 7).card) (large : 3005 < c) :
    2951 ≤ (d.layer 7).card := by
  have h1 := d.odd15_step large init 2 4 8 171 385 21 1 19 55 2918 (by decide +kernel)
  exact d.odd15_step large h1 2 4 7 121 378 28 0 13 29 2951 (by decide +kernel)

end ARSmall.Data

theorem anti_ramsey_partition_sharp_odd_middle (r : ℕ) (hr : r = 11 ∨ r = 13 ∨ r = 15) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  refine ARSmall.reduce (by omega) _ (fun {c} d => ?_)
  rcases hr with rfl|rfl|rfl
  · by_cases h : 212 < c
    · exact anti_ramsey_partition_finite_cut d (.inr (.inl ⟨rfl,d.odd11 (d.initial11 h) h⟩))
    change c ≤ 210 + rainbow_zero_sum_free_number 6
    have t := ARRate.two_low (by decide : 4 ≤ 6)
    omega
  · by_cases h : 794 < c
    · exact anti_ramsey_partition_finite_cut d (.inr (.inr (.inl ⟨rfl,d.odd13 (d.initial13 h) h⟩)))
    change c ≤ 792 + rainbow_zero_sum_free_number 7
    have t := ARRate.two_low (by decide : 4 ≤ 7)
    omega
  by_cases h : 3005 < c
  · exact anti_ramsey_partition_finite_cut d (.inr (.inr (.inr ⟨rfl,d.odd15 (d.initial15 h) h⟩)))
  change c ≤ 3003 + rainbow_zero_sum_free_number 8
  have t := ARRate.two_low (by decide : 4 ≤ 8)
  omega
