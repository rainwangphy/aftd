import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromTwenty
import AFTD.Kb.Tcs.AntiRamseyPartitionHoleBound
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleEnd
import AFTD.Kb.Tcs.AntiRamseyPartitionResidualLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromThirtySix
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionNearStarOdd
import AFTD.Kb.Tcs.RainbowPartitionJointLayers
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_sharp_from_sixteen

Topic: combinatorics   Node: 72ccb7c49523

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r ≥ 16 and r = 14. Uses the collision injection of Section 4.1 with new layer estimates.

For r at least 16 and also for r equal to 14 the number of colours in a rainbow-partition-free colouring is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARRate
open Nat Finset ARWeight ARArc ARMix ARCol

def casesOK (r : ℕ) : Prop := r = 14 ∨ r = 16 ∨ r = 17 ∨ r = 19

def tariff (r j : ℕ) : ℕ :=
  let row := match r with
    | 14 => [0,1087,15305,73462,202021,168351,116551,0]
    | 16 => [0,98,1834,11982,64280,59335,46621,31081,0]
    | 17 => [0,39,816,6113,17116,49446,42382,31081,21854]
    | _ => [0,4,86,822,3757,15370,14345,11656,8228,5587]
  (row[j]?).getD 0

def total (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total r k + tariff r (k+1)

def Dn : ℕ := 100000000
def ch (r a : ℕ) : ℕ := factorial r / (factorial a * factorial (r-a))
def wtN (r k a : ℕ) := if a = k then ch r (k-1) else ch r a

def test (r k a j b t z : ℕ) : Prop :=
  Dn * wtN r k a * wtN r k j * z * ch r t ≤
    tariff r (min t (r-t)) * (ch r (k-1))^2 * ch r a * ch (r-a) b

instance (r k a j b t z : ℕ) : Decidable (test r k a j b t z) := by
  unfold test
  infer_instance

def localTest (r k a j : ℕ) : Prop :=
  (0 < a → 0 < j → 2*a ≤ j → test r k a j (j-a) (j-a) 1) ∧
  (0 < a → 0 < j → 2*min a j + max a j ≤ r →
    min a j + min (r-(a+j)) (a+j) ≤ r-k →
    test r k a j j (r-(a+j)) 2)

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
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  unfold allTest at ok
  have q := List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q j (List.mem_range.mpr (by omega)))

def rate (r j : ℕ) : ℚ := (tariff r j : ℚ) / Dn
def amount (r k : ℕ) : ℚ := (total r k : ℚ) / Dn

lemma dn : (0:ℚ) < Dn := by norm_num [Dn]
lemma rp (r j : ℕ) : 0 ≤ rate r j := div_nonneg (by positivity) dn.le
lemma ap (r k : ℕ) : 0 ≤ amount r k := div_nonneg (by positivity) dn.le
lemma charges (r k : ℕ) : ∑ j ∈ Ico 1 (k+1), rate r j = amount r k := by
  induction k with
  | zero => simp [amount,total]
  | succ k ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ k+1), ih]
    simp [rate,amount,total,add_div]

lemma ch_eq {r a : ℕ} (ha : a ≤ r) : ch r a = r.choose a :=
  (choose_eq_factorial_div_factorial ha).symm

lemma mass_eq {r k a : ℕ} (hr : 2*k ≤ r) (ha : a ≤ k) :
    mass r k a = (wtN r k a : ℚ)/r.choose (k-1) := by
  unfold wtN ARWeight.mass
  split
  · rw [ch_eq (by omega : k-1 ≤ r)]
    have pos : (0:ℚ) < r.choose (k-1) := by exact_mod_cast choose_pos (by omega : k-1 ≤ r)
    exact (div_self pos.ne').symm
  rw [ch_eq (by omega : a ≤ r)]

lemma translate {r k a j b t z : ℕ} (hr : 2*k ≤ r) (ha : a ≤ k) (hj : j ≤ k)
    (hb : b ≤ r-a) (ht : t ≤ r) (h : test r k a j b t z) :
    mass r k a * mass r k j * ((z:ℚ) * frequency r a b) * (r.choose t:ℚ) ≤
      rate r (peak r t) := by
  have da : a ≤ r := by omega
  have nk : k-1 ≤ r := by omega
  unfold test at h
  rw [ch_eq ht,ch_eq nk,ch_eq da,ch_eq hb] at h
  have q : (Dn:ℚ) * wtN r k a * wtN r k j * z * r.choose t ≤
      (tariff r (peak r t):ℚ) * (r.choose (k-1):ℚ)^2 * r.choose a * (r-a).choose b := by
    unfold ARWeight.peak
    exact_mod_cast h
  rw [mass_eq hr ha,mass_eq hr hj]
  have p1 : (0:ℚ) < r.choose (k-1) := by exact_mod_cast choose_pos nk
  have p2 : (0:ℚ) < r.choose a := by exact_mod_cast choose_pos da
  have p3 : (0:ℚ) < (r-a).choose b := by exact_mod_cast choose_pos hb
  have p4 := dn
  unfold rate ARArc.frequency
  field_simp
  linarith only [q]

noncomputable section
open scoped Classical
variable {r k c : ℕ} (d : Data r c k)

def heavy (X : SetR r) : Prop :=
  r-k-X.card < (d.R (d.f X)).card ∧ (d.R (d.f X)).card < k

set_option maxHeartbeats 1000000 in
lemma light_price (ok : casesOK r) {p : Pair c}
    (h : collide d p) (hl : ¬heavy d (fold d p)) :
    bill d p * r.choose (fold d p).card ≤ rate r (fold d p).card := by
  obtain ⟨i,j⟩ := p
  change collision d i j at h
  have hr := d.size
  have hi := (d.rank i).2.1
  have hj := (d.rank j).2.1
  have pi := card_pos.mpr (d.rank i).1
  have pj := card_pos.mpr (d.rank j).1
  have checked := verified ok hr hi hj
  change mass r k (d.R i).card * mass r k (d.R j).card * cost d.R i j *
    (r.choose (target k (rem d i j)).card : ℚ) ≤ rate r (target k (rem d i j)).card
  rw [target_size hr, reflect _ _ (by simpa using card_le_univ (rem d i j))]
  rcases h.2 with sub|⟨dj,lt⟩
  · have nest := (nested d h.1 sub).2
    rw [cost,if_pos ⟨h.1,sub⟩,rem,if_pos sub,card_sdiff_of_subset sub]
    have a := checked.1 pi pj nest
    simpa only [Nat.cast_one,one_mul] using
      translate hr.1 hi hj (b := (d.R j).card-(d.R i).card)
        (t := (d.R j).card-(d.R i).card) (z := 1) (by omega) (by omega) a
  have ns := ARCol.not_sub d dj
  have sep := (separate d h.1 dj).2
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
    unfold heavy
    rcases col with e|e <;> rw [e] <;> omega
  rw [cm] at lo
  rw [cost,if_neg (fun e => ns e.2),if_pos ⟨lt,dj⟩,rem,if_neg ns,card_compl,
    Fintype.card_fin,card_union_of_disjoint dj]
  simpa only [Nat.cast_ofNat] using
    translate hr.1 hi hj (b := (d.R j).card) (t := r-((d.R i).card+(d.R j).card))
      (z := 2) (by omega) (by omega) (checked.2 pi pj sep lo)



lemma separate_bill (ok : casesOK r) (P I : Finset (Fin c)) (hi : ∀ i ∈ I, i ∉ P)
    (E : ℚ) (ex : ∀ j : ℕ, 0 < j → j ≤ k → ((exsets d P j).card : ℚ) ≤ E*r.choose j)
    (B D : ℕ) (be : B = (r-1).choose (r-k))
    (de : D = B - ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card) :
    (∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j) * B ≤
      (E*B)*amount r k + 2*k*D*price r k := by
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
        (E*B)*rate r j + 2*D*price r k := by
    let G := L.filter (fun p => F p = j)
    have b := mem_Ico.mp hj
    have sub (p) (hp : p ∈ G) : fold d p ∈ exsets d P j := by
      obtain ⟨a,e⟩ := mem_filter.mp hp
      rw [← e]
      exact covered d P I hi p (mem_filter.mp a).1 (col _ a)
    have inj : Set.InjOn (fold d) (↑G : Set (Pair c)) := by
      intro p hp q hq eq
      obtain ⟨x,y⟩ := anti_ramsey_partition_unique_collision d _ _ _ _
        (col _ (mem_filter.mp hp).1) (col _ (mem_filter.mp hq).1)
        (target_inj k _ _ eq)
      exact Prod.ext x y
    let A := G.filter (fun p => heavy d (fold d p))
    have num : (G.card : ℚ) ≤ E*r.choose j :=
      (Nat.cast_le.mpr (card_le_card_of_injOn _ sub inj)).trans (ex j b.1 (by omega))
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
        rate r j + (if heavy d (fold d p) then 2*price r k else 0) := by
      obtain ⟨a,e⟩ := mem_filter.mp hp
      rw [← e]
      split
      · exact (unit_bound d (col _ a)).trans (le_add_of_nonneg_left (rp _ _))
      next h => exact (light_price d ok (col _ a) h).trans (le_add_of_nonneg_right le_rfl)
    refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum costOne) (by positivity)) ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change ((G.card:ℚ) * rate r j + (A.card:ℚ) * (2 * price r k)) * B ≤ _
    have h1 := mul_le_mul_of_nonneg_right num (mul_nonneg (rp r j) (Nat.cast_nonneg B))
    have h2 := mul_le_mul_of_nonneg_right few (pp r k)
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
  rw [sum_add_distrib,← mul_sum, sum_const,nsmul_eq_mul,show W.card = k by simp [W]]
  unfold W
  rw [charges]
  exact le_of_eq (by ring)

end
end ARRate



namespace ARRate
open Nat Finset ARWeight ARMix ARArc

lemma two_low {m : ℕ} (hm : 4 ≤ m) : 2 ≤ rainbow_zero_sum_free_number m := by
  let p : ℕ → Fin 2 := fun a => if a = 1 ∨ a+1=m then 1 else 0
  have h := anti_ramsey_partition_cyclic_bound (by omega : 3 ≤ m) p (by
    intro a b ha hb e
    simp only [p]
    split_ifs <;> first | rfl | omega) (by
    intro a b d _ _ _ _
    by_cases ha : p a = p b
    · exact Or.inl ha
    by_cases hb : p a = p d
    · exact Or.inr (.inl hb)
    exact Or.inr (.inr (by omega)))
  have sub : ({p 1,p 2} : Finset _) ⊆ (Ico 1 m).image p := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image.mpr ⟨1,mem_Ico.mpr ⟨by decide,by omega⟩,rfl⟩,
      mem_image.mpr ⟨2,mem_Ico.mpr ⟨by decide,by omega⟩,rfl⟩⟩
  have ne : p 1 ≠ p 2 := by
    simp [p,show 2+1 ≠ m by omega]
  have f := card_le_card sub
  rw [card_pair ne] at f
  exact f.trans h

def cap (k : ℕ) := if k = 8 then 164 else 540

set_option maxHeartbeats 1500000 in
lemma numeric {r k : ℕ} (h : casesOK r) (hr : 2*k ≤ r ∧ r ≤ 2*k+1) :
    let L := if r = 2*k then 1 else k
    let u := r-2*k+1
    let B := (r-1).choose (r-k)
    (r:ℚ)*(7*L*amount r k + 2*k*price r k) ≤ u ∧
    (r ≠ 2*k →
      ARNear.Thin k (cap k) ∧
      (r:ℚ)*((B:ℚ)*amount r k + 2*k*((cap k:ℚ)+1)*price r k) ≤
        (u:ℚ)*((cap k:ℚ)+1) + ((k:ℚ)+u)*2) := by
  dsimp only
  have q : r*(7*(if r = 2*k then 1 else k)*total r k*balanced r +
      2*k*(scale r k)^2*Dn) ≤ (r-2*k+1)*Dn*balanced r ∧
      (r ≠ 2*k → (k^2 * cap k ≤ ch (2*k) (k-1) ∧ (k = 8 → cap k ≤ 164)) ∧
      r*(ch (r-1) (r-k)*total r k*balanced r + 2*k*(cap k+1)*(scale r k)^2*Dn) ≤
        ((r-2*k+1)*(cap k+1)+(k+(r-2*k+1))*2)*Dn*balanced r) := by
    have e : k = r/2 := by omega
    subst k
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  have p : (0:ℚ) < balanced r := by exact_mod_cast bp _
  have pos := dn
  have hk : 1 ≤ k := by unfold casesOK at h;omega
  constructor
  · have f : (r:ℚ)*(7*((if r = 2*k then 1 else k : ℕ):ℚ)*total r k*balanced r +
        2*k*(scale r k:ℚ)^2*Dn) ≤ ((r-2*k+1:ℕ):ℚ)*Dn*balanced r := by exact_mod_cast q.1
    unfold amount ARWeight.price
    field_simp
    linarith only [f]
  intro o
  obtain ⟨a,b⟩ := q.2 o
  rw [ch_eq (by omega : k-1 ≤ 2*k)] at a
  refine ⟨a,?_⟩
  rw [ch_eq (by omega : r-k ≤ r-1)] at b
  have f : (r:ℚ)*(((r-1).choose (r-k):ℚ)*total r k*balanced r +
      2*k*((cap k:ℚ)+1)*(scale r k:ℚ)^2*Dn) ≤
      (((r-2*k+1:ℕ):ℚ)*((cap k:ℚ)+1)+((k:ℚ)+((r-2*k+1:ℕ):ℚ))*2)*Dn*balanced r :=
    by exact_mod_cast b
  unfold amount ARWeight.price
  field_simp
  linarith only [f]

variable {r k c : ℕ}

lemma thin_of_charge (ok : casesOK r) (hr : 2*k ≤ r ∧ r ≤ 2*k+1)
    (odd : r ≠ 2*k) (D : ℕ)
    (bad : ((r-2*k+1:ℕ):ℚ)*D + ((k:ℚ)+((r-2*k+1:ℕ):ℚ))*2 <
      (r:ℚ)*(((r-1).choose (r-k):ℚ)*amount r k + 2*k*D*price r k)) :
    ARNear.Thin k D := by
  obtain ⟨coef,t⟩ := numeric ok hr
  obtain ⟨small,u⟩ := t odd
  have le : D ≤ cap k := by
    by_contra! hx
    have mo : (cap k:ℚ)+1 ≤ D := by exact_mod_cast hx
    have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℚ) r)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 7)
        (Nat.cast_nonneg (if r = 2*k then 1 else k))) (ap r k))
    have m := mul_nonneg (sub_nonneg.mpr coef) (sub_nonneg.mpr mo)
    have g := mul_nonneg nonneg (sub_nonneg.mpr mo)
    linarith only [m,g,u,bad]
  exact ⟨(Nat.mul_le_mul_left _ le).trans small.1,fun e => le.trans (small.2 e)⟩

open scoped Classical
noncomputable section
lemma conclusion (d : Data r c k) (ok : casesOK r) :
    c ≤ (r-1).choose (r-k) + rainbow_zero_sum_free_number (r-k) := by
  have sp := d.size
  have hk := d.lower
  obtain ⟨ht,_⟩ := anti_ramsey_partition_missing d
  let B := (r-1).choose (r-k)
  let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
  let D := B-T
  let L := if r = 2*k then 1 else k
  by_contra! large
  have small (odd : r ≠ 2*k) : ARNear.Thin k D := by
    have q := two_low (by omega : 4 ≤ r-k)
    have raw := ARMed.fee_shift d univ 2 (by rw [Finset.card_univ,Fintype.card_fin];omega) ht
    have ex (j : ℕ) (_ : 0 < j) (_ : j ≤ k) :
        ((exsets d ∅ j).card : ℚ) ≤ 1*r.choose j := by
      have sub : exsets d ∅ j ⊆ powersetCard j (univ : SetR r) := filter_subset _ _
      have a := card_le_card sub
      rw [card_powersetCard,Finset.card_univ,Fintype.card_fin] at a
      rw [one_mul]
      exact_mod_cast a
    have z := separate_bill d ok ∅ univ (by simp) 1 ex B D rfl rfl
    rw [one_mul] at z
    refine thin_of_charge ok sp odd D ?_
    dsimp only at raw
    rw [Nat.cast_ofNat] at raw
    rw [mul_assoc (r:ℚ)] at raw
    exact raw.trans_le (mul_le_mul_of_nonneg_left z (by positivity))
  obtain ⟨s,se,hm⟩ := ARMed.setup d (by unfold casesOK at ok;omega) small
  obtain ⟨P,pc,ex⟩ := anti_ramsey_partition_residual_layers s hm
  let I := (univ : Finset (Fin c)) \ P
  have eq : I.card + P.card = c := by
    unfold I
    rw [card_sdiff_add_card_eq_card (subset_univ P),Finset.card_univ,Fintype.card_fin]
  have charge := ARMed.fee d I (by omega) ht
  have bound := separate_bill d ok P I (fun _ h => (mem_sdiff.mp h).2) (7*s.ε) ex B D rfl rfl
  have coef := (numeric ok sp).1
  have mult := mul_le_mul_of_nonneg_right se (ap r k)
  change s.ε*B*amount r k ≤ (L:ℚ)*D*amount r k at mult
  have final := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg (α := ℚ) D)
  change (r:ℚ)*(7*L*amount r k+2*k*price r k)*D ≤ ((r-2*k+1:ℕ):ℚ)*D at final
  change ((r-2*k+1:ℕ):ℚ)*D < (r:ℚ)*(∑ i ∈ I, ∑ j ∈ I,
    ARWeight.wt d i * ARWeight.wt d j * cost d.R i j)*B at charge
  have a := mul_le_mul_of_nonneg_left mult (Nat.cast_nonneg (α := ℚ) r)
  have b := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℚ) r)
  linarith only [a,b,charge,final]

end
end ARRate

theorem anti_ramsey_partition_sharp_from_sixteen (r : ℕ) (hr : 16 ≤ r ∨ r = 14) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  by_cases h : 20 ≤ r ∨ r = 18
  · exact anti_ramsey_partition_sharp_from_twenty r h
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
  exact ARRate.conclusion d (by unfold ARRate.casesOK;omega)
