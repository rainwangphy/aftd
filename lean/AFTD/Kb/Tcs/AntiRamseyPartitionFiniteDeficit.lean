import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromSixteen
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromTwenty
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromThirtySix
import AFTD.Kb.Tcs.AntiRamseyPartitionResidualLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionHoleBound
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleEnd
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RainbowPartitionJointLayers

/-!
# anti_ramsey_partition_finite_deficit

Topic: combinatorics   Node: 96db3a48e6bd

Provenance: helper lemma. OP-4114, arXiv:2612.30376 Question 6.1. Auxiliary estimate for the remaining odd orders. Uses minimum representatives and the collision method of Section 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026).

In orders 11, 13 and 15, if a colouring with minimum representatives uses more than two colours beyond the full star size, the deficit at rank floor(r/2) from that star size is at most 61, 77 and 122 respectively.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ARInitial
open Nat Finset ARWeight ARMix ARCol ARArc
open ARRate (ch ch_eq wtN Dn mass_eq dn heavy)

-- Experiment 86393. The light price is paid on every layer. Only remainders
-- avoiding both the top representatives and their complements may incur
-- the surcharge. Test both prices at each possible pair of ranks.
def casesOK (r : ℕ) : Prop := r = 11 ∨ r = 13 ∨ r = 15

def light (r j : ℕ) : ℕ :=
  let row := match r with
    | 11 => [0,55556,462963,1785715,1587302,1333334]
    | 13 => [0,5102,61219,185186,529101,432901,336701]
    | _ => [0,450,7336,41323,165290,151516,116551,85629]
  (row[j]?).getD 0

def extra (r j : ℕ) : ℕ :=
  let row := match r with
    | 11 => [0,0,0,0,1269841,1166666]
    | 13 => [0,0,0,0,352734,448934,368767]
    | _ => [0,0,0,0,0,134199,143190,126886]
  (row[j]?).getD 0

def test (r k a j b t z v : ℕ) : Prop :=
  Dn * wtN r k a * wtN r k j * z * ch r t ≤
    v * (ch r (k-1))^2 * ch r a * ch (r-a) b

instance (r k a j b t z v : ℕ) : Decidable (test r k a j b t z v) := by
  unfold test
  infer_instance

def localTest (r k a j : ℕ) : Prop :=
  (0 < a → 0 < j → 2*a ≤ j → test r k a j (j-a) (j-a) 1 (light r (peak r (j-a)))) ∧
  (0 < a → 0 < j → 2*min a j + max a j ≤ r →
    test r k a j j (r-(a+j)) 2 (light r (peak r (r-(a+j))) + extra r (peak r (r-(a+j)))) ∧
    (min a j + min (r-(a+j)) (a+j) ≤ r-k →
      test r k a j j (r-(a+j)) 2 (light r (peak r (r-(a+j))))))

instance (r k a j : ℕ) : Decidable (localTest r k a j) := by
  unfold localTest
  infer_instance

def allTest (r k : ℕ) :=
  ((List.range (k+1)).all fun a =>
    (List.range (k+1)).all fun j => decide (localTest r k a j))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma verified {r k : ℕ} (h : casesOK r) (hr : 2*k ≤ r ∧ r ≤ 2*k+1)
    {a j : ℕ} (ha : a ≤ k) (hj : j ≤ k) : localTest r k a j := by
  have ok : allTest r k = true := by
    have e : k = r/2 := by omega
    subst k
    rcases h with rfl|rfl|rfl <;> decide +kernel
  unfold allTest at ok
  have q := List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q j (List.mem_range.mpr (by omega)))

def total (f : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f r k + f r (k+1)

def rate (f : ℕ → ℕ → ℕ) (r j : ℕ) : ℚ := (f r j : ℚ) / Dn
def amount (f : ℕ → ℕ → ℕ) (r k : ℕ) : ℚ := (total f r k : ℚ) / Dn

lemma rp (f : ℕ → ℕ → ℕ) (r j : ℕ) : 0 ≤ rate f r j := div_nonneg (by positivity) dn.le

lemma charges (f : ℕ → ℕ → ℕ) (r k : ℕ) :
    ∑ j ∈ Ico 1 (k+1), rate f r j = amount f r k := by
  induction k with
  | zero => simp [amount,total]
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ k+1), ih]
    simp [rate,amount,total,add_div]

lemma translate {r k a j b t z v : ℕ} (hr : 2*k ≤ r) (ha : a ≤ k) (hj : j ≤ k)
    (hb : b ≤ r-a) (ht : t ≤ r) (h : test r k a j b t z v) :
    mass r k a * mass r k j * ((z:ℚ)*frequency r a b) * (r.choose t:ℚ) ≤ (v:ℚ)/Dn := by
  have da : a ≤ r := by omega
  have nk : k-1 ≤ r := by omega
  unfold test at h
  rw [ch_eq ht,ch_eq nk,ch_eq da,ch_eq hb] at h
  have q : (Dn:ℚ) * wtN r k a * wtN r k j * z * r.choose t ≤
      (v:ℚ) * (r.choose (k-1):ℚ)^2 * r.choose a * (r-a).choose b := by
    exact_mod_cast h
  rw [mass_eq hr ha,mass_eq hr hj]
  have p1 : (0:ℚ) < r.choose (k-1) := by exact_mod_cast choose_pos nk
  have p2 : (0:ℚ) < r.choose a := by exact_mod_cast choose_pos da
  have p3 : (0:ℚ) < (r-a).choose b := by exact_mod_cast choose_pos hb
  have p4 := dn
  unfold ARArc.frequency
  field_simp
  linarith only [q]

noncomputable section
open scoped Classical
variable {r k c : ℕ} (d : Data r c k)

lemma unit_price (ok : casesOK r) {p : Pair c} (h : collide d p) :
    bill d p * r.choose (fold d p).card ≤ rate light r (fold d p).card +
      (if heavy d (fold d p) then rate extra r (fold d p).card else 0) := by
  obtain ⟨i,j⟩ := p
  change collision d i j at h
  have hr := d.size
  have hi := (d.rank i).2.1
  have hj := (d.rank j).2.1
  have pi := card_pos.mpr (d.rank i).1
  have pj := card_pos.mpr (d.rank j).1
  have checked := verified ok hr hi hj
  change mass r k (d.R i).card * mass r k (d.R j).card * cost d.R i j *
    (r.choose (target k (rem d i j)).card : ℚ) ≤ rate light r (target k (rem d i j)).card +
      (if heavy d (fold d (i,j)) then rate extra r (target k (rem d i j)).card else 0)
  rw [target_size hr, reflect _ _ (by simpa using card_le_univ (rem d i j))]
  rcases h.2 with sub|⟨dj,lt⟩
  · have nest := (ARCol.nested d h.1 sub).2
    refine le_trans ?_ (le_add_of_nonneg_right (by split; exact rp _ _ _; exact le_rfl))
    rw [cost,if_pos ⟨h.1,sub⟩,rem,if_pos sub,card_sdiff_of_subset sub]
    simpa only [Nat.cast_one,one_mul,rate] using
      translate hr.1 hi hj (b := (d.R j).card-(d.R i).card)
        (t := (d.R j).card-(d.R i).card) (z := 1) (by omega) (by omega)
        (checked.1 pi pj nest)
  have ns := ARCol.not_sub d dj
  have sep := (ARCol.separate d h.1 dj).2
  have both := checked.2 pi pj sep
  rw [cost,if_neg (fun e => ns e.2),if_pos ⟨lt,dj⟩,rem,if_neg ns,card_compl,
    Fintype.card_fin,card_union_of_disjoint dj]
  split
  · simpa only [Nat.cast_ofNat,Nat.cast_add,add_div,rate] using
      translate hr.1 hi hj (b := (d.R j).card) (t := r-((d.R i).card+(d.R j).card))
        (z := 2) (by omega) (by omega) both.1
  rename_i hl
  have cm : (fold d (i,j)).card = min (r-((d.R i).card+(d.R j).card))
      ((d.R i).card+(d.R j).card) := by
    change (target k (rem d i j)).card = _
    rw [target_size hr,rem,if_neg ns,card_compl,Fintype.card_fin,card_union_of_disjoint dj]
    unfold ARWeight.peak
    omega
  have lo : min (d.R i).card (d.R j).card + (fold d (i,j)).card ≤ r-k := by
    by_contra! bad
    apply hl
    have col : d.f (fold d (i,j)) = i ∨ d.f (fold d (i,j)) = j := by
      change d.f (target k (rem d i j)) = i ∨ d.f (target k (rem d i j)) = j
      rcases target_choice k (rem d i j) with e|e <;> rw [e]
      · exact rem_colour d h
      rw [d.flip]
      exact rem_colour d h
    unfold ARRate.heavy
    rcases col with e|e <;> rw [e] <;> omega
  rw [cm] at lo
  simpa only [Nat.cast_ofNat,rate,add_zero] using
    translate hr.1 hi hj (b := (d.R j).card) (t := r-((d.R i).card+(d.R j).card))
      (z := 2) (by omega) (by omega) (both.2 lo)

lemma separate_bill (ok : casesOK r) (I : Finset (Fin c))
    (B D : ℕ) (be : B = (r-1).choose (r-k))
    (de : D = B - ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card) :
    (∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j) * B ≤
      (B:ℚ)*amount light r k + (D:ℚ)*amount extra r k := by
  let L := (I ×ˢ I).filter (collide d)
  let W := Ico 1 (k+1)
  let F := fun p : Pair c => (fold d p).card
  have col (p) (hp : p ∈ L) := (mem_filter.mp hp).2
  have first : (∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j) =
      ∑ p ∈ L, bill d p := by
    unfold L
    rw [sum_filter,← sum_product']
    refine sum_congr rfl (fun p _ => ?_)
    split
    · rfl
    next h => exact no_cost d h
  have one (j : ℕ) (hj : j ∈ W) :
      (∑ p ∈ L.filter (fun p => F p = j), bill d p) * B ≤
        (B:ℚ)*rate light r j + (D:ℚ)*rate extra r j := by
    let G := L.filter (fun p => F p = j)
    have b := mem_Ico.mp hj
    have sub (p) (hp : p ∈ G) : fold d p ∈ powersetCard j (univ : SetR r) :=
      mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hp).2⟩
    have inj : Set.InjOn (fold d) (↑G : Set (Pair c)) := by
      intro p hp q hq eq
      obtain ⟨x,y⟩ := anti_ramsey_partition_unique_collision d _ _ _ _
        (col _ (mem_filter.mp hp).1) (col _ (mem_filter.mp hq).1)
        (target_inj k _ _ eq)
      exact Prod.ext x y
    let A := G.filter (fun p => heavy d (fold d p))
    have num : (G.card : ℚ) ≤ r.choose j := by
      have t := card_le_card_of_injOn _ sub inj
      rw [card_powersetCard,Finset.card_univ,Fintype.card_fin] at t
      exact_mod_cast t
    have few : (A.card:ℚ)*B ≤ (D:ℚ)*r.choose j := by
      have size : (A.image (fold d)).card = A.card :=
        card_image_of_injOn (inj.mono (filter_subset _ _))
      have t := anti_ramsey_partition_hole_bound d b.1 (by omega : j ≤ k)
        (A.image (fold d)) (by
          intro X hx
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
          obtain ⟨e,h⟩ := mem_filter.mp hp
          have f : (fold d p).card = j := (mem_filter.mp e).2
          exact ⟨f,by rw [← f];exact h⟩)
      dsimp only at t
      rw [size,← be,← de] at t
      exact_mod_cast t
    have z : (0:ℚ) < r.choose j := by
      have := d.size
      exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
    apply le_of_mul_le_mul_right _ z
    rw [mul_right_comm, sum_mul]
    have costOne (p) (hp : p ∈ G) : bill d p * (r.choose j:ℚ) ≤
        rate light r j + (if heavy d (fold d p) then rate extra r j else 0) := by
      obtain ⟨a,e⟩ := mem_filter.mp hp
      rw [← e]
      exact unit_price d ok (col _ a)
    refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum costOne) (by positivity)) ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change ((G.card:ℚ)*rate light r j + (A.card:ℚ)*rate extra r j)*B ≤ _
    have h1 := mul_le_mul_of_nonneg_right num (mul_nonneg (rp light r j) (Nat.cast_nonneg B))
    have h2 := mul_le_mul_of_nonneg_right few (rp extra r j)
    linarith only [h1,h2]
  rw [first]
  have all : (∑ j ∈ W, ∑ p ∈ L.filter (fun p => F p = j), bill d p) =
      ∑ p ∈ L, bill d p := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    rw [sum_ite_eq,if_pos (show F p ∈ W from range_fold d (col _ hp))]
  rw [← all,sum_mul]
  refine (sum_le_sum one).trans ?_
  unfold W
  rw [sum_add_distrib,← mul_sum,← mul_sum,charges,charges]

def cap (r : ℕ) := if r = 11 then 61 else if r = 13 then 77 else 122

lemma numeric (ok : casesOK r) (hr : 2*k ≤ r ∧ r ≤ 2*k+1) (D : ℕ)
    (h : 2*(D:ℚ) + ((k:ℚ)+2)*2 <
      (r:ℚ)*(((r-1).choose (r-k):ℚ)*amount light r k + (D:ℚ)*amount extra r k)) :
    D ≤ cap r := by
  have cert : r*total extra r k ≤ 2*Dn ∧
      r*(ch (r-1) (r-k)*total light r k + (cap r+1)*total extra r k) ≤
        (2*(cap r+1)+(k+2)*2)*Dn := by
    have e : k = r/2 := by omega
    subst k
    rcases ok with rfl|rfl|rfl <;> decide +kernel
  have hk : 1 ≤ k := by unfold casesOK at ok; omega
  rw [ch_eq (by omega : r-k ≤ r-1)] at cert
  unfold amount at h
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← mul_div_assoc,lt_div_iff₀ dn] at h
  have rhs : (2*D+(k+2)*2)*Dn <
      r*((r-1).choose (r-k)*total light r k + D*total extra r k) := by exact_mod_cast h
  by_contra! bad
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show cap r+1 ≤ D by omega)
  rw [hn] at rhs
  nlinarith only [rhs,cert.2,Nat.mul_le_mul_right n cert.1]

lemma deficit (ok : casesOK r) (large : (r-1).choose (r-k) + 2 < c) :
    (r-1).choose (r-k) -
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card ≤ cap r := by
  have sp := d.size
  have odd : r-2*k+1 = 2 := by unfold casesOK at ok; omega
  obtain ⟨ht,_⟩ := anti_ramsey_partition_missing d
  let B := (r-1).choose (r-k)
  let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
  let D := B-T
  have raw := ARMed.fee_shift d univ 2
    (by rw [Finset.card_univ,Fintype.card_fin];exact large) ht
  have z := separate_bill d ok univ B D rfl rfl
  dsimp only at raw
  rw [odd,Nat.cast_ofNat,mul_assoc (r:ℚ)] at raw
  exact numeric ok sp D (raw.trans_le (mul_le_mul_of_nonneg_left z (by positivity)))

lemma initial (d : ARSmall.Data r c) (ok : casesOK r)
    (large : (r-1).choose (r-r/2) + 2 < c) :
    (r-1).choose (r-r/2) - (d.layer (r/2)).card ≤ cap r := by
  let e : ARMix.Data r c (r/2) :=
    ⟨d.f,d.R,d.rank,d.least,d.flip,d.tri,by omega,by unfold casesOK at ok;omega⟩
  unfold ARSmall.Data.layer
  rw [card_image_of_injective _ (show Function.Injective d.R from e.injective)]
  exact deficit e ok large

end
end ARInitial

theorem anti_ramsey_partition_finite_deficit {r c : ℕ} (d : ARSmall.Data r c)
    (hr : r = 11 ∨ r = 13 ∨ r = 15) (large : (r-1).choose (r-r/2) + 2 < c) :
    (r-1).choose (r-r/2) - (d.layer (r/2)).card ≤
      (if r = 11 then 61 else if r = 13 then 77 else 122) := by
  exact ARInitial.initial d hr large
