import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionNearStarOdd
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromThirtySix
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge
import AFTD.Kb.Tcs.AntiRamseyPartitionResidualLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleEnd
import AFTD.Kb.Tcs.AntiRamseyPartitionLargeStability
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_sharp_from_twenty

Topic: combinatorics   Node: b05a26ce7198

Provenance: formalization of a published result. Source: AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates. Theorem 1 of the December preprint for r ≥ 20 and r = 18. Different proof by matching circular prefixes and using the complementary pair charge of Section 4.1.

For every r at least 20 and also for r equal to 18 the number of colours in a rainbow-partition-free colouring is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARMed
open ARWeight

set_option maxHeartbeats 1500000 in
lemma rates {r k : ℕ} (hi : 2*k ≤ r ∧ r ≤ 2*k+1) (hr : 20 ≤ r ∨ r = 18) (hu : r < 36) :
    (r ≠ 2*k → 2*(r:ℚ)*k^3*price r k ≤ ((r-2*k+1:ℕ):ℚ)) ∧
    14*(r:ℚ)*k*((if r = 2*k then 1 else k : ℕ):ℚ)*price r k ≤ ((r-2*k+1:ℕ):ℚ) := by
  have cost :
      (r ≠ 2*k → 2*r*k^3*(scale r k)^2 ≤ (r-2*k+1)*balanced r) ∧
      14*r*k*(if r = 2*k then 1 else k)*(scale r k)^2 ≤ (r-2*k+1)*balanced r := by
    have e : k = r/2 := by omega
    subst k
    rcases hr with hr|rfl
    · interval_cases r <;> decide +kernel
    decide +kernel
  have pos : (0:ℚ) < balanced r := by exact_mod_cast bp r
  constructor
  · intro odd
    rw [price,← mul_div_assoc,div_le_iff₀ pos]
    exact_mod_cast cost.1 odd
  rw [price,← mul_div_assoc,div_le_iff₀ pos]
  exact_mod_cast cost.2

end ARMed

namespace ARMed
open Finset ARWeight ARArc

lemma fee_unit {r k a : ℕ} (hi : 2*k ≤ r) (hk : 5 ≤ k) (ha : a ≤ k) :
    (k : ℚ) + ((r-2*k+1 : ℕ) : ℚ) -
      (if a = k then ((r-2*k+1 : ℕ) : ℚ) else 0) =
    (r : ℚ) * (mass r k a / r.choose a) * (r-1).choose (r-k) := by
  have symm : (r-1).choose (r-k) = (r-1).choose (k-1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have er : r-1+1 = r := by omega
  by_cases e : a = k
  · subst a
    have b : r * (r-1).choose (r-k) = k * r.choose k := by
      have z := Nat.add_one_mul_choose_eq (r-1) (k-1)
      rw [er,show k-1+1 = k by omega] at z
      rw [symm,z,Nat.mul_comm (r.choose k)]
    rw [if_pos rfl,add_sub_cancel_right,show mass r k k = 1 from if_pos rfl,
      ARCycleEnd.normalize (by omega) b]
  have b : r * (r-1).choose (r-k) = (r-(k-1)) * r.choose (k-1) := by
    have z := Nat.choose_mul_succ_eq (r-1) (k-1)
    rw [er] at z
    rw [symm,Nat.mul_comm r,z,Nat.mul_comm (r.choose (k-1))]
  have pos : (0 : ℚ) < r.choose a := by
    exact_mod_cast Nat.choose_pos (show a ≤ r by omega)
  rw [if_neg e,sub_zero,show mass r k a = (r.choose a : ℚ) / r.choose (k-1) from if_neg e,
    div_right_comm,div_self pos.ne',ARCycleEnd.normalize (by omega) b,
    ← Nat.cast_add,show k+(r-2*k+1) = r-(k-1) by omega]

lemma fee_shift {r c k : ℕ} (d : ARMix.Data r c k) (I : Finset (Fin c))
    (q : ℕ) (big : (r-1).choose (r-k) + q < I.card)
    (ht : ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card ≤
      (r-1).choose (r-k)) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    ((r-2*k+1 : ℕ) : ℚ)*((B-T : ℕ) : ℚ) + ((k:ℚ) + ((r-2*k+1 : ℕ) : ℚ))*q <
      (r:ℚ)*(∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j)*B := by
  dsimp only
  have hi := d.size
  have hk := d.lower
  have cycle := anti_ramsey_partition_cycle_charge (by omega : 0 < r) hi d.R I
    (fun i _ => ⟨card_pos.mpr (d.rank i).1,(d.rank i).2.1⟩) (ARWeight.wt d)
    (fun i _ => ⟨mass_nonneg _ _ _,(limits hi.1 _ (d.rank i).2.1).1⟩)
  have scaled := mul_le_mul_of_nonneg_right cycle
    (show (0 : ℚ) ≤ (r-1).choose (r-k) by positivity)
  have paid := sum_congr (rfl : I = I) (fun i _ =>
    fee_unit hi.1 hk (d.rank i).2.1)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_mul,← mul_sum] at paid
  have top : ((I.filter (fun i => (d.R i).card = k)).card : ℚ) ≤
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun i => (d.R i).card = k)
      (subset_univ I))
  have more : ((r-1).choose (r-k) : ℚ) + q < I.card := by exact_mod_cast big
  have gain := mul_lt_mul_of_pos_right more
    (show (0 : ℚ) < (k:ℚ) + ((r-2*k+1 : ℕ) : ℚ) by
      rw [← Nat.cast_add, Nat.cast_pos]
      omega)
  have debit := mul_le_mul_of_nonneg_right top
    (show (0 : ℚ) ≤ ((r-2*k+1 : ℕ) : ℚ) by positivity)
  rw [Nat.cast_sub ht]
  unfold ARWeight.wt at scaled ⊢
  linarith only [paid,scaled,gain,debit]

lemma fee {r c k : ℕ} (d : ARMix.Data r c k) (I : Finset (Fin c))
    (big : (r-1).choose (r-k) < I.card)
    (ht : ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card ≤
      (r-1).choose (r-k)) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    ((r-2*k+1 : ℕ) : ℚ)*((B-T : ℕ) : ℚ) <
      (r:ℚ)*(∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j)*B := by
  simpa only [Nat.cast_zero,mul_zero,add_zero] using fee_shift d I 0 big ht

end ARMed

namespace ARMed
open Finset ARMix
open scoped FinsetFamily
open scoped Classical
noncomputable section
variable {r c k : ℕ}

lemma make_at (d : Data r c k) (U : SetR r) (hu : U.card = 2*k) (D L : ℕ)
    (hm : ((powersetCard (r-k) U).filter (fun X => miss d X)).card ≤ (if r = 2*k then 2 else 1)*(L*D)) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤ (L:ℚ)*D ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  have h := d.size
  have hk := d.lower
  let m := r-k
  let B := (r-1).choose m
  let M := powersetCard m U
  let G := M.filter (fun X => d.low X)
  let W := M.filter (miss d)
  have gw : G.card ≤ W.card := by
    apply card_le_card
    intro X hX
    obtain ⟨mem,lo⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem,miss_of_low d X (mem_powersetCard.mp mem).2 lo⟩
  let lowFamily := powersetCard (U.card-m) U
  let F := lowFamily.filter (fun X => d.low (X ∪ Uᶜ))
  have col (X : SetR r) : d.low (U \ X) ↔ d.low (X ∪ Uᶜ) := by
    have e : U \ X = (X ∪ Uᶜ)ᶜ := by ext; simp [and_comm]
    unfold Data.low
    rw [e,d.flip]
  have fg : F.card ≤ G.card := by
    apply card_le_card_of_injOn (fun X => U \ X)
    · intro X hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
        by rw [card_sdiff_of_subset xs,xc];unfold m;omega⟩,(col _).mpr e⟩
    intro X hx Y hy e
    have xs := (mem_powersetCard.mp (mem_filter.mp hx).1).1
    have ys := (mem_powersetCard.mp (mem_filter.mp hy).1).1
    change U \ X = U \ Y at e
    have eq := congrArg (fun Z : SetR r => U \ Z) e
    simpa only [Finset.sdiff_sdiff_eq_self xs,Finset.sdiff_sdiff_eq_self ys] using eq
  let α : ℕ := if r = 2*k then 2 else 1
  have one : α*B ≤ U.card.choose m := by
    rw [hu]; exact (choose_center h hk).ge
  have two : U.card.choose (U.card-m) = U.card.choose m :=
    Nat.choose_symm_of_eq_add (by unfold m; omega)
  have pos : 0 < B := Nat.choose_pos (by unfold m;omega)
  let ε := ((L:ℚ)*D)/B
  have eb : 0 ≤ ε := by unfold ε;positivity
  have eq : ε * (B:ℚ) = (L:ℚ)*D := div_mul_cancel₀ _ (by positivity)
  have aux (j n : ℕ) (le : j ≤ W.card) (den : α*B ≤ n) : (j:ℚ)/n ≤ ε := by
    have pa : 0 < α := by unfold α;split <;> decide
    have pn : 0 < n := (Nat.mul_pos pa pos).trans_le den
    rw [div_le_iff₀ (by positivity : (0:ℚ)<n)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show ((α*B:ℕ):ℚ) ≤ n by exact_mod_cast den) eb)
    rw [Nat.cast_mul,← mul_assoc,mul_comm ε, mul_assoc,eq]
    exact_mod_cast le.trans hm
  have left : layer U (U.card-m) (fun T => ind (d.low (T ∪ Uᶜ))) ≤ ε := by
    unfold ARMix.layer ARMix.ind
    rw [sum_boole]
    exact aux _ _ (fg.trans gw) (one.trans two.ge)
  have right : layer U m (fun T => ind (d.low T)) ≤ ε := by
    unfold ARMix.layer ARMix.ind
    rw [sum_boole]
    exact aux _ _ gw one
  have extra : layer U m (fun X => ind (miss d X)) ≤ ε := by
    unfold ARMix.layer ARMix.ind
    rw [sum_boole]
    exact aux _ _ le_rfl one
  exact ⟨⟨U,hu,ε,eb,left,right⟩,eq.le,extra⟩

lemma get_setup (d : Data r c k) (H : Finset (SetR r))
    (hint : (H : Set (SetR r)).Intersecting)
    (hs : (H : Set (SetR r)).Sized k) (rank : ∀ X ∈ H, ¬miss d X)
    (hb : H.card ≤ (r-1).choose (r-k))
    (large : r ≠ 2*k → 8 ≤ k)
    (small : r ≠ 2*k → ARNear.Thin k ((r-1).choose (r-k) - H.card)) :
    ∃ s : Setup d, s.ε*((r-1).choose (r-k) : ℚ) ≤
      ((if r = 2*k then 1 else k : ℕ) : ℚ)*((r-1).choose (r-k) - H.card : ℕ) ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  have hi := d.size
  have hk := d.lower
  let B := (r-1).choose (r-k)
  let D := B-H.card
  have sum : H.card + D = B := Nat.add_sub_of_le hb
  have cent := choose_center hi hk
  by_cases ev : r = 2*k
  · let U := (univ : SetR r)
    have hu : U.card = 2*k := by simp [U,ev]
    refine make_at d U hu D (if r = 2*k then 1 else k) ?_
    let M := powersetCard (r-k) U
    have sub : H ∪ Hᶜˢ ⊆ M.filter (fun S => ¬ miss d S) := by
      intro X hx
      refine mem_filter.mpr ?_
      rcases mem_union.mp hx with a|a
      · exact ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [hs a];omega⟩,rank _ a⟩
      have mem := mem_compls.mp a
      have h := hs mem
      rw [card_compl,Fintype.card_fin] at h
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,?_⟩
      simpa only [miss_flip] using rank _ mem
    have low := card_le_card sub
    have hh : Disjoint H Hᶜˢ := disjoint_left.mpr fun X a b =>
      hint a (mem_compls.mp b) disjoint_compl_right
    rw [card_union_of_disjoint hh,card_compls] at low
    have tot : (M.filter (miss d)).card + (M.filter (fun S => ¬ miss d S)).card = M.card := card_filter_add_card_filter_not (miss d)
    have cm : M.card = 2*B := by
      rw [show M = powersetCard _ U from rfl,card_powersetCard,hu,cent,if_pos ev]
    simp only [if_pos ev]
    change (M.filter (miss d)).card ≤ 2*(1*D)
    omega
  have odd : r = 2*k+1 := by omega
  have eq : (2*k).choose (k-1) = B := by
    unfold B
    rw [show r-1=2*k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  obtain ⟨v,hv⟩ := ARNear.near odd (large ev) H hint hs
    (by rw [eq]; exact small ev)
  rw [eq] at hv
  let U := (univ : SetR r).erase v
  have hu : U.card = 2*k := by simp [U,odd]
  refine make_at d U hu D (if r = 2*k then 1 else k) ?_
  let M := powersetCard (r-k) U
  have le : (H.filter (fun S => v ∈ S)).card ≤ (M.filter (fun S => ¬miss d S)).card := by
    refine card_le_card_of_injOn (fun X => Xᶜ) ?_ (fun _ _ _ _ h => compl_injective h)
    intro X e
    obtain ⟨he,vm⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_compl,Fintype.card_fin,hs he]⟩,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨fun i => mem_compl.mp ha (i.symm ▸ vm),mem_univ _⟩
    simpa only [miss_flip] using rank _ he
  have split := card_filter_add_card_filter_not (s := H) (fun S => v ∈ S)
  have tot : (M.filter (miss d)).card + (M.filter (fun S => ¬ miss d S)).card = M.card := card_filter_add_card_filter_not (miss d)
  have cm : M.card = B := by unfold M;rw [card_powersetCard,hu,cent,if_neg ev,one_mul]
  change (H.filter (fun S => v ∉ S)).card ≤ (k-1)*D at hv
  have add : (k-1)*D + D = k*D := by
    calc
      _ = (k-1+1)*D := by rw [Nat.add_mul,one_mul]
      _ = k*D := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  simp only [if_neg ev]
  change (M.filter (miss d)).card ≤ 1*(k*D)
  omega

lemma setup {r c k : ℕ} (d : ARMix.Data r c k) (odd : r ≠ 2*k → 8 ≤ k)
    (small : r ≠ 2*k → ARNear.Thin k ((r-1).choose (r-k) -
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card)) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    ∃ s : Setup d, s.ε*(B:ℚ) ≤ ((if r = 2*k then 1 else k : ℕ) : ℚ)*((B-T : ℕ) : ℚ) ∧
      layer s.U (r-k) (fun X => ind (miss d X)) ≤ s.ε := by
  classical
  have sp := d.size
  have hk := d.lower
  let J := (univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)
  let H := J.image d.R
  have uniform : (H : Set (SetR r)).Sized k := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact (mem_filter.mp hi).2
  have hint : (H : Set (SetR r)).Intersecting := by
    intro S hS X hX dis
    obtain ⟨i,a,rfl⟩ := mem_image.mp hS
    obtain ⟨j,b,rfl⟩ := mem_image.mp hX
    by_cases e : i = j
    · subst j
      obtain ⟨x,hx⟩ := (d.rank i).1
      exact disjoint_left.mp dis hx hx
    have hi := (mem_filter.mp a).2
    have hj := (mem_filter.mp b).2
    exact (d.big i j e (by omega) (by omega)).2 dis
  have kept : ∀ X ∈ H, ¬ miss d X := by
    intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    exact fun h => h.1 (congrArg d.R (d.rank i).2.2)
  have bound : H.card ≤ (r-1).choose (r-k) := by
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado hint uniform (by omega)
  have hj : H.card = J.card := card_image_of_injective _ d.injective
  have sol := get_setup d H hint uniform kept bound odd (by rw [hj]; exact small)
  rw [hj] at sol
  exact sol

end
end ARMed

namespace ARMed
open ARWeight ARMix ARArc Finset
open scoped Classical
noncomputable section
variable {r k c : ℕ}

lemma raw (d : Data r c k) :
    (∑ i : Fin c, ∑ j : Fin c, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j) ≤
      2*k*price r k := by
  have cap (j : ℕ) (_ : 0 < j) (_ : j ≤ k) :
      ((exsets d ∅ j).card : ℚ) ≤ 7*(1/7:ℚ)*r.choose j := by
    have h : exsets d ∅ j ⊆ powersetCard j (univ : SetR r) := filter_subset _ _
    have a := card_le_card h
    rw [card_powersetCard,card_univ,Fintype.card_fin] at a
    rw [show (7:ℚ)*(1/7)=1 by norm_num,one_mul]
    exact_mod_cast a
  exact (bill_bound d ∅ univ (by simp) (1/7) cap).trans_eq (by ring)

lemma initial_deficit {B D : ℕ} {z u : ℚ} (hu : 0 < u)
    (upper : 2*(r:ℚ)*k^3*price r k ≤ u)
    (low : u*D < r*z*B) (high : z ≤ 2*k*price r k) :
    k^2*D ≤ B := by
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = (k:ℚ)^2 * (u*D) := by ring
    _ ≤ (k:ℚ)^2 * (r*z*B) := mul_le_mul_of_nonneg_left low.le (by positivity)
    _ ≤ (k:ℚ)^2 * (r*(2*k*price r k)*B) := by gcongr
    _ = 2*(r:ℚ)*k^3*price r k*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (by positivity)

lemma final_charge {B D L : ℕ} {z u ε : ℚ} (upper : 14*(r:ℚ)*k*L*price r k ≤ u)
    (cut : ε*B ≤ L*(D:ℚ)) (high : z ≤ 14*k*ε*price r k) :
    r*z*B ≤ u*D := by
  have q := pp r k
  calc
    _ ≤ (r:ℚ)*(14*k*ε*price r k)*B := by gcongr
    _ = (ε*B)*(14*r*k*price r k) := by ring
    _ ≤ (L*(D:ℚ))*(14*r*k*price r k) := by gcongr
    _ = 14*(r:ℚ)*k*L*price r k*D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (by positivity)

lemma conclusion (d : Data r c k) (hr : 20 ≤ r ∨ r = 18) (hu : r < 36) :
    c ≤ (r-1).choose (r-k) + rainbow_zero_sum_free_number (r-k) := by
  have sp := d.size
  obtain ⟨ht,_⟩ := anti_ramsey_partition_missing d
  obtain ⟨a,b⟩ := rates sp hr hu
  by_contra! large
  have h := fee d univ (by rw [card_univ,Fintype.card_fin];omega) ht
  have pos : (0:ℚ) < (↑(r-2*k+1 : ℕ) : ℚ) := by positivity
  have claim (e : r ≠ 2*k) : ARNear.Thin k ((r-1).choose (r-k) -
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card) := by
    refine ⟨?_,by omega⟩
    have t := initial_deficit pos (a e) h (raw d)
    rwa [show 2*k = r-1 by omega, Nat.choose_symm_of_eq_add (show r-1=k-1+(r-k) by omega)]
  obtain ⟨s,se,hm⟩ := setup d (by omega) claim
  obtain ⟨P,pc,ex⟩ := anti_ramsey_partition_residual_layers s hm
  let I := (univ : Finset (Fin c)) \ P
  have eq : I.card + P.card = c := by
    unfold I
    rw [card_sdiff_add_card_eq_card (subset_univ P),card_univ,Fintype.card_fin]
  have charge := fee d I (by omega) ht
  have bound := bill_bound d P I (fun _ h => (mem_sdiff.mp h).2) _ ex
  exact (not_lt_of_ge (final_charge b se bound)) charge

end
end ARMed

theorem anti_ramsey_partition_sharp_from_twenty (r : ℕ) (hr : 20 ≤ r ∨ r = 18) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  by_cases h : 36 ≤ r
  · exact anti_ramsey_partition_sharp_from_thirty_six r h
  unfold anti_ramsey_partition_number
  let S := {c : ℕ | ∃ f : {s : Finset (Fin r) // s.Nonempty ∧ s ≠ Finset.univ} → Fin c,
    Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,csSup_empty]
    exact Nat.zero_le _
  refine csSup_le h ?_
  rintro c ⟨f,sur,hf⟩
  obtain ⟨g,R,rank,lo,flip,tri⟩ := anti_ramsey_partition_rank_data (by omega) f sur hf
  let d : ARMix.Data r c (r/2) := ⟨g,R,rank,lo,flip,tri,by omega,by omega⟩
  rw [show (r+1)/2 = r-r/2 by omega]
  exact ARMed.conclusion d hr (by omega)
