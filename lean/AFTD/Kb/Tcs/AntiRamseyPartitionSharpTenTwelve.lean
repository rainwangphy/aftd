import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromSixteen
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromTwenty
import AFTD.Kb.Tcs.AntiRamseyPartitionResidualLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleCharge
import AFTD.Kb.Tcs.AntiRamseyPartitionCycleEnd
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromThirtySix
import AFTD.Kb.Tcs.RainbowPartitionJointLayers
import AFTD.Kb.Tcs.AntiRamseyPartitionLargeStability
import AFTD.Kb.Tcs.AntiRamseyPartitionNearStarOdd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AntiRamseyPartitionLowPalette
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_sharp_ten_twelve

Topic: combinatorics   Node: ab439ba80e8a

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 10 and r = 12. Uses the collision injection of Section 4.1 and paired prefix estimates.

For r = 10 and r = 12 the maximum number of colours in a rainbow-partition-free colouring of the nonempty proper subsets of an r-element set is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace AREven
open Finset RainbowLayer ARArc
open scoped Classical
noncomputable section
variable {r c k : ℕ}

-- Two opposite prefixes suffice. Repeat their two lists on the first and
-- second halves respectively, so that the successor permutation is its
-- own inverse and each disjoint collision has only one possible partner.
lemma track (hr : 0 < r) (ev : r = 2*k) :
    ∃ g : Track r k, ∀ t, g.p (g.p t) = t := by
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨g⟩ := tracks hr ev.ge
  let d : Fin r := ⟨k, by omega⟩
  have de : d.val = k := rfl
  let b : Fin r → Fin r := fun t => if t.val < k then 0 else g.p 0
  let U := fun t => g.U (b t)
  have apart (t : Fin r) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
      Disjoint (U t i) (U (t+d) j) := by
    unfold U b
    rw [Fin.val_add_eq_ite,de]
    by_cases h : t.val < k
    · rw [if_pos h,if_neg (by omega : ¬r ≤ t.val+k),if_neg (by omega : ¬t.val+k < k)]
      exact g.apart 0 i j hi hj
    rw [if_neg h,if_pos (by omega : r ≤ t.val+k),if_pos (by omega : t.val+k-r < k)]
    exact (g.apart 0 j i hj hi).symm
  refine ⟨⟨U,Equiv.addRight d,fun t => g.size (b t),fun t => g.nest (b t),apart⟩,?_⟩
  intro t
  have dd : d + d = 0 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,de,Fin.val_zero]
    split <;> omega
  change t + d + d = t
  rw [add_assoc,dd,add_zero]

variable (R : Fin c → Patch r) (w : Fin c → ℚ)

def cost (i j : Fin c) : ℚ :=
  if i ≠ j ∧ R i ⊆ R j then frequency r (R i).card ((R j).card-(R i).card)
  else if i < j ∧ Disjoint (R i) (R j) then frequency r (R i).card (R j).card
    else 0

lemma one_start (g : Track r k) (inv : ∀ t, g.p (g.p t) = t)
    (i j : Fin c) (t : Fin r) (hpos : 0 < (R i).card)
    (hi : (R i).card ≤ k) (hj : (R j).card ≤ k) (hw : 0 ≤ w i * w j) :
    (∑ u : Fin r, mean (loss g R w (i,t) (j,u))) ≤ w i*w j*cost R i j := by
  by_cases b : i < j ∧ Disjoint (R i) (R j)
  · have ns : ¬(i ≠ j ∧ R i ⊆ R j) := by
      obtain ⟨x,hx⟩ := card_pos.mp hpos
      exact fun a => disjoint_left.mp b.2 hx (a.2 hx)
    have none (u : Fin r) (h : u ≠ g.p t) : ¬edge g R (i,t) (j,u) := by
      rintro (⟨a,s,_⟩|⟨_,_,e|e⟩)
      · exact ns ⟨a,s⟩
      · exact h e.symm
      · change t = g.p u at e
        exact h (by rw [e,inv])
    rw [cost,if_neg ns,if_pos b,
      sum_eq_single_of_mem (g.p t) (mem_univ _) (fun u _ n =>
        absent g R w i j t u (none u n))]
    exact separate g R w i j t _ hi hj hw b.2 (Or.inl rfl)
  simpa only [cost,ARArc.cost,if_neg b] using ARArc.at_start g R w i j t hpos hi hj hw

lemma charge (hr : 0 < r) (ev : r = 2*k)
    (I : Finset (Fin c)) (lim : ∀ i ∈ I, 0 < (R i).card ∧ (R i).card ≤ k)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) :
    (r:ℚ) * (∑ i ∈ I, w i / r.choose (R i).card) ≤ k +
      (r:ℚ) * (∑ i ∈ I, ∑ j ∈ I, w i*w j*cost R i j) := by
  obtain ⟨g,inv⟩ := track hr ev
  have a := average g R w I lim hw (by omega)
  simp only [sum_product] at a
  have one (i : Fin c) (h : i ∈ I) :
      (∑ t : Fin r, mean (credit g R w (i,t))) =
        r * (w i / r.choose (R i).card) := by
    simp only [single_mean g R w i _ (lim _ h).2,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  rw [sum_congr rfl one,← mul_sum] at a
  refine a.trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  refine le_trans (sum_le_sum (fun t _ => sum_le_sum (fun j hj =>
    one_start R w g inv i j t (lim _ hi).1 (lim _ hi).2 (lim _ hj).2
      (mul_nonneg (hw _ hi).1 (hw _ hj).1)))) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

open ARWeight

lemma fee_shift (d : ARMix.Data r c k) (ev : r = 2*k) (I : Finset (Fin c))
    (q : ℕ) (big : (r-1).choose (r-k) + q ≤ I.card)
    (ht : ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card ≤
      (r-1).choose (r-k)) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    ((B-T : ℕ) : ℚ) + ((k:ℚ)+1)*q ≤
      (r:ℚ)*(∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j)*B := by
  dsimp only
  have hk := d.lower
  have cycle := charge d.R (ARWeight.wt d) (by omega : 0 < r) ev I
    (fun i _ => ⟨card_pos.mpr (d.rank i).1,(d.rank i).2.1⟩)
    (fun i _ => ⟨mass_nonneg _ _ _,(limits d.size.1 _ (d.rank i).2.1).1⟩)
  have scaled := mul_le_mul_of_nonneg_right cycle
    (show (0 : ℚ) ≤ (r-1).choose (r-k) by positivity)
  have paid := sum_congr (rfl : I = I) (fun i _ =>
    ARMed.fee_unit d.size.1 hk (d.rank i).2.1)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_mul,← mul_sum,show r-2*k+1 = 1 by omega,Nat.cast_one] at paid
  have top : ((I.filter (fun i => (d.R i).card = k)).card : ℚ) ≤
      ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card := by
    exact_mod_cast card_le_card (filter_subset_filter (fun i => (d.R i).card = k)
      (subset_univ I))
  have more : ((r-1).choose (r-k) : ℚ) + q ≤ I.card := by exact_mod_cast big
  have gain := mul_le_mul_of_nonneg_right more (show (0 : ℚ) ≤ (k:ℚ) + 1 by positivity)
  rw [Nat.cast_sub ht]
  unfold ARWeight.wt at scaled ⊢
  linarith only [paid,scaled,gain,top]

variable (d : ARMix.Data r c k)

def bill (p : Pair c) := ARWeight.wt d p.1 * ARWeight.wt d p.2 * cost d.R p.1 p.2

lemma no_cost {p : Pair c} (h : ¬collide d p) : bill d p = 0 := by
  have x : ¬(p.1 ≠ p.2 ∧ d.R p.1 ⊆ d.R p.2) := fun e => h ⟨e.1,Or.inl e.2⟩
  have y : ¬(p.1 < p.2 ∧ Disjoint (d.R p.1) (d.R p.2)) :=
    fun e => h ⟨e.1.ne,Or.inr ⟨e.2,e.1⟩⟩
  simp [bill,cost,x,y]

end
end AREven

namespace AREven
open Finset ARWeight ARMix
open scoped Classical
noncomputable section
variable {r c k : ℕ} (d : Data r c k)

-- Add all middle remainders to the selected middle representatives.
-- No new complementary pair can occur, so this remains intersecting.
lemma middle (ev : r = 2*k) (I : Finset (Fin c)) :
    let B := (r-1).choose (r-k)
    let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
    (((I ×ˢ I).filter (collide d)).filter fun p => (fold d p).card = k).card ≤ B-T := by
  dsimp only
  have hk := d.lower
  let J := (univ : Finset (Fin c)).filter fun i => (d.R i).card = k
  let G := ((I ×ˢ I).filter (collide d)).filter fun p => (fold d p).card = k
  let X := fun p : Pair c => ARCol.rem d p.1 p.2
  let H := J.image d.R
  let F := G.image X
  have col (p) (hp : p ∈ G) : ARCol.collision d p.1 p.2 :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  have unique (p) (hp : p ∈ G) (q) (hq : q ∈ G) (same : X p = X q ∨ X p = (X q)ᶜ) :
      p = q := by
    obtain ⟨a,b⟩ := anti_ramsey_partition_unique_collision d _ _ _ _ (col p hp) (col q hq) same
    exact Prod.ext a b
  have sz : (↑(H ∪ F) : Set (SetR r)).Sized k := by
    intro A hA
    rcases mem_union.mp hA with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have a : (target k (X p)).card = k := (mem_filter.mp hp).2
    rw [target_size d.size] at a
    unfold ARWeight.peak at a
    omega
  have apart : Disjoint H F := by
    refine disjoint_left.mpr ?_
    intro A hA mA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨p,hp,a⟩ := mem_image.mp mA
    exact (ARCol.unchosen d (col p hp) i).1 a
  have inter : (↑(H ∪ F) : Set (SetR r)).Intersecting := by
    intro A hA B hB dj
    have eq : A = Bᶜ := eq_of_subset_of_card_le
      (fun _ h => mem_compl.mpr (disjoint_left.mp dj h)) (by
        rw [card_compl,Fintype.card_fin,sz hB,sz hA]; omega)
    rcases mem_union.mp hA with a|a <;> rcases mem_union.mp hB with b|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      obtain ⟨j,_,rfl⟩ := mem_image.mp b
      have e : i = j := by
        have z := congrArg d.f eq
        rwa [d.flip,(d.rank i).2.2,(d.rank j).2.2] at z
      subst j
      obtain ⟨x,hx⟩ := (d.rank i).1
      exact disjoint_left.mp dj hx hx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      exact (ARCol.unchosen d (col p hp) i).2 eq.symm
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact (ARCol.unchosen d (col p hp) i).2 (by change (X p)ᶜ = _;rw [eq,compl_compl])
    obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    obtain ⟨q,hq,rfl⟩ := mem_image.mp b
    have e := unique p hp q hq (Or.inr eq)
    subst q
    obtain ⟨x,hx⟩ := (ARCol.decode d (col p hp)).pos
    exact disjoint_left.mp dj hx hx
  have hc : H.card = J.card := card_image_of_injective _ d.injective
  have fc : F.card = G.card :=
    card_image_of_injOn (fun p hp q hq a => unique p hp q hq (Or.inl a))
  have bound : (H ∪ F).card ≤ (r-1).choose (r-k) := by
    rw [Nat.choose_symm_of_eq_add (show r-1 = r-k+(k-1) by omega)]
    exact erdos_ko_rado inter sz (by omega)
  rw [card_union_of_disjoint apart,hc,fc] at bound
  change G.card ≤ (r-1).choose (r-k) - J.card
  omega

-- A mode on one side of a split covers the other side except for mismatches
-- on the modal layer and failures of the middle cut.
lemma partner (ev : r = 2*k) (s : Setup d) (a : ℕ) (ha : 0 < a) (hb : a < k)
    (p : Fin c) (ph : layer s.U (k-a) (fun T => ind (d.f T ≠ p)) ≤ 2*s.ε) :
    layer s.U a (fun T => ind (d.f T ≠ p)) ≤ 3*s.ε := by
  have hs := s.size
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq (show k-a ≤ s.U.card by omega)
  obtain ⟨A,az,ac⟩ := exists_subset_card_eq (show a ≤ (s.U \ B).card by
    rw [card_sdiff_of_subset bs];omega)
  obtain ⟨as,ad⟩ := subset_sdiff.mp az
  let u := fun T : SetR r => ind (d.f T ≠ p)
  let t := fun T : SetR r => ind (d.low T)
  have ee : (B ∪ A).card = r-k := by rw [card_union_of_disjoint ad.symm,ac,bc];omega
  have e := uniform as u
  rw [ac] at e
  change layer s.U a u ≤ _
  rw [← e]
  calc
    _ ≤ avg s.U (fun σ => t ((B ∪ A).image σ) + u (B.image σ)) := by
      refine avg_le fun σ _ => ?_
      rw [image_union]
      have cb := card_image_of_injective B σ.injective
      have ca := card_image_of_injective A σ.injective
      have he := d.same (A := B.image σ) (B := A.image σ) (by omega) (by omega)
        (by omega) (by omega) ((disjoint_image σ.injective).mpr ad.symm)
      unfold t u ARMix.ind
      split_ifs <;> norm_num
      all_goals grind
    _ ≤ _ := by
      rw [avg_add, uniform (union_subset bs as), uniform bs,ee,bc]
      unfold t u
      linarith only [s.right,ph]

lemma modes (ev : r = 2*k) (s : Setup d) :
    ∃ P : Finset (Fin c), P.card ≤ k/2 ∧ ∀ j : ℕ, 0 < j → j < k →
      ((exsets d P j).card : ℚ) ≤ (if k ≤ 2*j then 2 else 3)*s.ε*r.choose j := by
  have ne : Nonempty (Fin c) := ⟨d.f ∅⟩
  choose! w hw using anti_ramsey_partition_layer_mode s
  let P := (Ico (k-k/2) k).image w
  have hs := s.size
  have allU : s.U = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin];omega)
  refine ⟨P,card_image_le.trans (by rw [Nat.card_Ico];omega),?_⟩
  intro j hj hj'
  let a := if k ≤ 2*j then j else k-j
  have wa : w a ∈ P := mem_image.mpr ⟨a,mem_Ico.mpr (by unfold a;split <;> omega),rfl⟩
  have q : layer s.U j (fun X => ind (d.f X ≠ w a)) ≤
      (if k ≤ 2*j then 2 else 3)*s.ε := by
    unfold a
    split
    · exact hw j hj hj'
    exact partner d ev s j hj hj' _ (hw (k-j) (by omega) (by omega))
  let f := fun X : SetR r => d.f X ∉ P ∧ miss d X
  have z : layer s.U j (fun X => ind (f X)) ≤ (if k ≤ 2*j then 2 else 3)*s.ε :=
    ARExc.weaker q fun X _ bad eq => bad.1 (eq.symm ▸ wa)
  have num := number_on_layer s.U j f (by omega) _ z
  rw [allU,card_univ,Fintype.card_fin] at num
  exact num

end
end AREven

namespace AREven
open Nat Finset ARWeight ARMix ARCol
open ARArc (frequency)
open ARRate (ch ch_eq wtN Dn mass_eq dn two_low)

-- Experiment 86374. The entries bound every fee after multiplying by
-- the size of the folded layer and by Dn. Both cases cost a single hit.
def tariff (r j : ℕ) : ℕ :=
  let row := match r with
    | 10 => [0,113379,765307,1632654,1632654,1224490]
    | _ => [0,11479,115741,330688,558036,496032,385803]
  (row[j]?).getD 0

def test (r k a j b t : ℕ) : Prop :=
  Dn * wtN r k a * wtN r k j * ch r t ≤
    tariff r (min t (r-t)) * (ch r (k-1))^2 * ch r a * ch (r-a) b

instance (r k a j b t : ℕ) : Decidable (test r k a j b t) := by
  unfold test
  infer_instance

def localTest (r k a j : ℕ) : Prop :=
  (0 < a → 0 < j → 2*a ≤ j → test r k a j (j-a) (j-a)) ∧
  (0 < a → 0 < j → 2*min a j + max a j ≤ r → test r k a j j (r-(a+j)))

instance (r k a j : ℕ) : Decidable (localTest r k a j) := by
  unfold localTest
  infer_instance

def allTest (r k : ℕ) :=
  ((List.range (k+1)).all fun a =>
    (List.range (k+1)).all fun j => decide (localTest r k a j))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma verified {r k : ℕ} (h : r = 10 ∨ r = 12) (ev : r = 2*k)
    {a j : ℕ} (ha : a ≤ k) (hj : j ≤ k) : localTest r k a j := by
  have ok : allTest r k = true := by
    have e : k = r/2 := by omega
    subst k
    rcases h with rfl|rfl <;> decide +kernel
  unfold allTest at ok
  have q := List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q j (List.mem_range.mpr (by omega)))

def rate (r j : ℕ) : ℚ := (tariff r j : ℚ) / Dn

lemma rp (r j : ℕ) : 0 ≤ rate r j := div_nonneg (by positivity) dn.le

lemma translate {r k a j b t : ℕ} (hr : 2*k ≤ r) (ha : a ≤ k) (hj : j ≤ k)
    (hb : b ≤ r-a) (ht : t ≤ r) (h : test r k a j b t) :
    mass r k a * mass r k j * frequency r a b * (r.choose t:ℚ) ≤ rate r (peak r t) := by
  have da : a ≤ r := by omega
  have nk : k-1 ≤ r := by omega
  unfold test at h
  rw [ch_eq ht,ch_eq nk,ch_eq da,ch_eq hb] at h
  have q : (Dn:ℚ) * wtN r k a * wtN r k j * r.choose t ≤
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

-- Double the layer bounds to make the half-cost at the middle integral.
def multiplier (k j : ℕ) : ℕ := if j = k then 1 else if k ≤ 2*j then 4 else 6

def total (r k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total r k j + multiplier k (j+1) * tariff r (j+1)

lemma charges (r k n : ℕ) : ∑ j ∈ Ico 1 (n+1), (multiplier k j:ℚ)*rate r j =
    (total r k n:ℚ)/Dn := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), ih]
    simp [rate,total,add_div,mul_div_assoc]

lemma numeric {r k : ℕ} (h : r = 10 ∨ r = 12) (ev : r = 2*k) :
    (r:ℚ)*((total r k k:ℚ)/Dn) < 2 := by
  have q : r * total r k k < 2 * Dn := by
    have e : k = r/2 := by omega
    subst k
    rcases h with rfl|rfl <;> decide +kernel
  rw [← mul_div_assoc,div_lt_iff₀ dn]
  exact_mod_cast q

noncomputable section
open scoped Classical
variable {r k c : ℕ} (d : Data r c k)

lemma unit_price (ok : r = 10 ∨ r = 12) (ev : r = 2*k) {p : Pair c}
    (h : collide d p) :
    bill d p * r.choose (fold d p).card ≤ rate r (fold d p).card := by
  obtain ⟨i,j⟩ := p
  change collision d i j at h
  have hr := d.size
  have hi := (d.rank i).2.1
  have hj := (d.rank j).2.1
  have pi := card_pos.mpr (d.rank i).1
  have pj := card_pos.mpr (d.rank j).1
  have checked := verified ok ev hi hj
  change mass r k (d.R i).card * mass r k (d.R j).card * cost d.R i j *
    (r.choose (target k (rem d i j)).card : ℚ) ≤ rate r (target k (rem d i j)).card
  rw [target_size hr, reflect _ _ (by simpa using card_le_univ (rem d i j))]
  rcases h.2 with sub|⟨dj,lt⟩
  · have nest := (ARCol.nested d h.1 sub).2
    rw [cost,if_pos ⟨h.1,sub⟩,rem,if_pos sub,card_sdiff_of_subset sub]
    exact translate hr.1 hi hj (b := (d.R j).card-(d.R i).card)
      (t := (d.R j).card-(d.R i).card) (by omega) (by omega) (checked.1 pi pj nest)
  have ns := ARCol.not_sub d dj
  have sep := (ARCol.separate d h.1 dj).2
  rw [cost,if_neg (fun e => ns e.2),if_pos ⟨lt,dj⟩,rem,if_neg ns,card_compl,
    Fintype.card_fin,card_union_of_disjoint dj]
  exact translate hr.1 hi hj (b := (d.R j).card) (t := r-((d.R i).card+(d.R j).card))
    (by omega) (by omega) (checked.2 pi pj sep)

lemma sum_bound (ok : r = 10 ∨ r = 12) (ev : r = 2*k)
    (P I : Finset (Fin c)) (hi : ∀ i ∈ I, i ∉ P)
    (B D : ℕ) (be : B = (r-1).choose (r-k))
    (de : D = B - ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card)
    (s : Setup d) (se : s.ε*B ≤ D)
    (ex : ∀ j : ℕ, 0 < j → j < k →
      ((exsets d P j).card : ℚ) ≤ (if k ≤ 2*j then 2 else 3)*s.ε*r.choose j) :
    2*(∑ i ∈ I, ∑ j ∈ I, ARWeight.wt d i * ARWeight.wt d j * cost d.R i j)*B ≤
      (D:ℚ)*((total r k k:ℚ)/Dn) := by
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
  have count (j : ℕ) (hj : j ∈ W) :
      2*((L.filter (fun p => F p = j)).card:ℚ)*B ≤
      (multiplier k j:ℚ)*D*r.choose j := by
    let G := L.filter (fun p => F p = j)
    have b := mem_Ico.mp hj
    by_cases top : j = k
    · subst j
      have n : G.card ≤ D := by rw [de,be]; exact middle d ev I
      have eq : r.choose k = 2*B := by
        have t := choose_center d.size d.lower
        rw [if_pos ev,← be,show r-k=k by omega,← ev] at t
        exact t
      have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n : (G.card:ℚ) ≤ D)
        (Nat.cast_nonneg (α := ℚ) B)
      rw [eq,multiplier,if_pos rfl]
      push_cast
      linarith only [le]
    have sub : G.card ≤ (exsets d P j).card := by
      refine card_le_card_of_injOn (fold d) ?_ ?_
      · intro p hp
        obtain ⟨a,e⟩ := mem_filter.mp hp
        rw [← e]
        exact covered d P I hi p (mem_filter.mp a).1 (col _ a)
      intro p hp q hq eq
      obtain ⟨x,y⟩ := anti_ramsey_partition_unique_collision d _ _ _ _
        (col _ (mem_filter.mp hp).1) (col _ (mem_filter.mp hq).1)
        (target_inj k _ _ eq)
      exact Prod.ext x y
    have num : (G.card : ℚ) ≤ (if k ≤ 2*j then 2 else 3)*s.ε*r.choose j :=
      (Nat.cast_le.mpr sub).trans (ex j b.1 (by omega))
    have n := mul_le_mul_of_nonneg_right num (Nat.cast_nonneg (α := ℚ) B)
    have t := mul_le_mul_of_nonneg_right se (Nat.cast_nonneg (α := ℚ) (r.choose j))
    rw [multiplier,if_neg top]
    split_ifs at n ⊢ <;> push_cast <;> linarith only [n,t]
  have one (j : ℕ) (hj : j ∈ W) :
      2*(∑ p ∈ L.filter (fun p => F p = j), bill d p)*B ≤
        (D:ℚ)*((multiplier k j:ℚ)*rate r j) := by
    let G := L.filter (fun p => F p = j)
    have z : (0:ℚ) < r.choose j := by
      have b := mem_Ico.mp hj
      exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
    have upper : (∑ p ∈ G, bill d p) * r.choose j ≤ (G.card:ℚ)*rate r j := by
      rw [sum_mul,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨a,e⟩ := mem_filter.mp hp
      rw [← e]
      exact unit_price d ok ev (col _ a)
    apply le_of_mul_le_mul_right _ z
    calc
      _ = 2*((∑ p ∈ G, bill d p)*r.choose j)*B := by ring
      _ ≤ 2*((G.card:ℚ)*rate r j)*B := by gcongr
      _ = (2*(G.card:ℚ)*B)*rate r j := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (count j hj) (rp r j)).trans_eq (by ring)
  rw [first]
  have all : (∑ j ∈ W, ∑ p ∈ L.filter (fun p => F p = j), bill d p) =
      ∑ p ∈ L, bill d p := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    rw [sum_ite_eq,if_pos (show F p ∈ W from range_fold d (col _ hp))]
  rw [← all,mul_sum,sum_mul,← charges,mul_sum]
  exact sum_le_sum one

include d in
lemma conclusion (ok : r = 10 ∨ r = 12) (ev : r = 2*k) :
    c ≤ (r-1).choose (r-k) + rainbow_zero_sum_free_number (r-k) := by
  have hk := d.lower
  obtain ⟨ht,_⟩ := anti_ramsey_partition_missing d
  let B := (r-1).choose (r-k)
  let T := ((univ : Finset (Fin c)).filter (fun i => (d.R i).card = k)).card
  let D := B-T
  by_contra! large
  obtain ⟨s,se,hm⟩ := ARMed.setup d (by omega) (by intro h; exact (h ev).elim)
  rw [if_pos ev,Nat.cast_one,one_mul] at se
  change s.ε*(B:ℚ) ≤ D at se
  have card (P : Finset (Fin c)) : (univ \ P).card + P.card = c := by
    rw [card_sdiff_add_card_eq_card (subset_univ P),Finset.card_univ,Fintype.card_fin]
  -- With no middle deficit the cyclic palette controls every layer exactly.
  by_cases z : D = 0
  · have bp : (0:ℚ) < B := by exact_mod_cast choose_pos (show r-k ≤ r-1 by omega)
    have zero : s.ε = 0 := by
      rw [z,Nat.cast_zero] at se
      exact le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; exact se) bp) s.rate
    obtain ⟨P,pc,ex⟩ := anti_ramsey_partition_residual_layers s hm
    let I := (univ : Finset (Fin c)) \ P
    have ce : I.card + P.card = c := card P
    have fee := ARMed.fee d I (by omega) ht
    have cost := ARWeight.bill_bound d P I (fun _ h => (mem_sdiff.mp h).2) _ ex
    rw [zero,mul_zero,zero_mul] at cost
    have le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℚ) r)) (Nat.cast_nonneg B)
    rw [mul_zero,zero_mul] at le
    dsimp only at fee
    rw [show (r-1).choose (r-k)-T = 0 from z,Nat.cast_zero,mul_zero] at fee
    exact fee.not_ge le
  -- Otherwise removing at most three colours leaves at least B, and the
  -- remaining cost is strictly smaller than the deficit it must cover.
  obtain ⟨P,pc,ex⟩ := modes d ev s
  let I := (univ : Finset (Fin c)) \ P
  have ce : I.card + P.card = c := card P
  have q := two_low (by omega : 4 ≤ r-k)
  have fee := fee_shift d ev I 0 (by omega) ht
  dsimp only at fee
  rw [Nat.cast_zero,mul_zero,add_zero] at fee
  have cost := sum_bound d ok ev P I (fun _ h => (mem_sdiff.mp h).2) B D rfl rfl s se ex
  have a := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℚ) r)
  have b := mul_lt_mul_of_pos_right (numeric ok ev)
    (show (0:ℚ) < D by exact_mod_cast Nat.pos_of_ne_zero z)
  linarith only [a,b,fee]

end
end AREven

theorem anti_ramsey_partition_sharp_ten_twelve (r : ℕ) (hr : r = 10 ∨ r = 12) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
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
  exact AREven.conclusion d hr (by omega)
